# frozen_string_literal: true

require_relative "version"

module Trustmark
  SOURCE = File.expand_path(__FILE__)
  SAFE_PARAMETER_NAME = /\A[_\p{L}][_\p{L}\p{N}]*\z/
  private_constant :SOURCE, :SAFE_PARAMETER_NAME
end

require_relative "sorbet_adapter"
require_relative "method_shape"
require_relative "internal"

# Runtime contracts for methods. Formal proof is a separate, optional check.
module Trustmark
  class DeclarationError < StandardError; end
  class Violation < StandardError; end
  class PreconditionError < Violation; end
  class PostconditionError < Violation; end
  class InvariantError < Violation; end

  module Boolean
    def self.===(value)
      true.equal?(value) || false.equal?(value)
    end
  end

  class Invariant
    attr_reader :guard_predicate, :checks

    def initialize(&definition)
      @guard_predicate = nil
      @checks = []
      instance_exec(&definition)
      raise DeclarationError, "invariant requires at least one check block" if @checks.empty?
      @checks.freeze
      freeze
    end

    def guard(&predicate)
      raise DeclarationError, "guard needs a block" unless predicate
      raise DeclarationError, "guard already declared" if @guard_predicate
      raise DeclarationError, "invariant guard must take no arguments" unless predicate.parameters.empty?
      @guard_predicate = predicate
    end

    def check(&predicate)
      raise DeclarationError, "check needs a block" unless predicate
      raise DeclarationError, "invariant check must take no arguments" unless predicate.parameters.empty?
      @checks << predicate
    end

    def check!(receiver, name)
      return if @guard_predicate && !receiver.instance_exec(&@guard_predicate)

      @checks.each_with_index do |predicate, index|
        next if receiver.instance_exec(&predicate)

        raise InvariantError, "#{name}: invariant #{index + 1} failed"
      end
    end
  end

  class Contract
    attr_reader :input_types, :return_type, :preconditions, :postconditions, :guard_predicate, :snapshot_capture

    def initialize(&definition)
      @preconditions = []
      @postconditions = []
      @pure = false
      @runtime_only = false
      @guard_predicate = nil
      @snapshot_capture = nil
      instance_exec(&definition)
      @input_types&.freeze
      @preconditions.freeze
      @postconditions.freeze
      freeze
    end

    def inputs(**types)
      raise DeclarationError, "inputs already declared" if @input_types
      raise DeclarationError, "inputs must be Ruby classes or modules" unless types.values.all? { |type| type.is_a?(Module) }
      @input_types = types
    end

    def returns(type)
      raise DeclarationError, "returns already declared" if @return_type
      raise DeclarationError, "returns must be a Ruby class or module" unless type.is_a?(Module)
      @return_type = type
    end

    # Predicates receive method arguments, in method parameter order.
    def requires(&predicate)
      raise DeclarationError, "requires needs a block" unless predicate
      @preconditions << predicate
    end

    # Predicates receive original arguments followed by the returned result.
    def ensures(&predicate)
      raise DeclarationError, "ensures needs a block" unless predicate
      @postconditions << predicate
    end

    # A declaration to be checked by the verifier, not a runtime sandbox.
    def pure? = @pure

    def pure
      raise DeclarationError, "contract cannot be both pure and runtime_only" if @runtime_only
      @pure = true
    end

    # Marks a contract as runtime-checked only so mixed files pass static verification.
    def runtime_only? = @runtime_only

    def runtime_only
      raise DeclarationError, "runtime_only does not take a block" if block_given?
      raise DeclarationError, "contract cannot be both pure and runtime_only" if @pure
      @runtime_only = true
    end

    # Optional predicate; when falsy, skips contract checks for the call.
    def guard(&predicate)
      raise DeclarationError, "guard needs a block" unless predicate
      raise DeclarationError, "guard already declared" if @guard_predicate
      @guard_predicate = predicate
    end

    # Optional before-state capture passed as the trailing argument to ensures.
    def snapshot(&capture)
      raise DeclarationError, "snapshot needs a block" unless capture
      raise DeclarationError, "snapshot already declared" if @snapshot_capture
      @snapshot_capture = capture
    end

    def snapshot? = !@snapshot_capture.nil?

    def stateful? = !@guard_predicate.nil? || !@snapshot_capture.nil?

    def validate!(parameters)
      positional = parameters.select { |kind, _| [:req, :opt].include?(kind) }.map(&:first)
      seen_optional = false
      positional.each do |kind|
        seen_optional = true if kind == :opt
        if seen_optional && kind == :req
          raise DeclarationError, "Trustmark does not support required parameters after optional parameters"
        end
      end
      supported = parameters.all? { |kind, name| [:req, :opt, :keyreq, :key].include?(kind) && name }
      unless supported
        raise DeclarationError, "Trustmark supports required and optional positional parameters and keyword parameters"
      end

      names = parameters.map(&:last)
      if input_types && input_types.keys != names
        raise DeclarationError, "inputs must match method parameter names and order"
      end

      validate_optional_hook!(@guard_predicate, parameters) if @guard_predicate
      validate_optional_hook!(@snapshot_capture, parameters) if @snapshot_capture
      preconditions.each { |predicate| validate_predicate!(predicate, parameters, false) }
      postconditions.each { |predicate| validate_predicate!(predicate, parameters, true) }
    end

    def validate_optional_hook!(hook, parameters)
      return if hook.parameters.empty?

      validate_predicate!(hook, parameters, false)
    end

    def validate_predicate!(predicate, parameters, postcondition)
      names = parameters.map(&:last)
      kinds = predicate.parameters
      return validate_positional_predicate!(kinds, names, postcondition) if kinds.all? { |kind, _| [:req, :opt].include?(kind) }

      validate_keyword_predicate!(kinds, parameters, names, postcondition)
    end

    def validate_positional_predicate!(kinds, names, postcondition)
      base_count = names.length + (postcondition ? 1 : 0)
      valid_counts = postcondition && snapshot? ? [base_count, base_count + 1] : [base_count]
      return if valid_counts.include?(kinds.length)

      raise DeclarationError, "contract predicate must take exactly #{valid_counts.join(" or ")} positional arguments"
    end

    def validate_keyword_predicate!(kinds, parameters, names, postcondition)
      method_keywords = parameters.any? { |kind, _| [:key, :keyreq].include?(kind) }
      raise DeclarationError, "contract predicate must take the method parameters" unless method_keywords

      if postcondition && snapshot? && names.include?(:before)
        raise DeclarationError, "snapshot cannot be combined with a keyword postcondition when a method parameter is named :before"
      end

      keys = kinds.map(&:last)
      return validate_all_keyword_predicate!(keys, names, postcondition) if kinds.all? { |kind, _| [:key, :keyreq].include?(kind) }

      validate_mixed_predicate!(kinds, parameters, postcondition)
    end

    def validate_all_keyword_predicate!(keys, names, postcondition)
      expected = names + (postcondition ? [:result] : [])
      allowed = postcondition && snapshot? ? [expected, expected + [:before]] : [expected]
      return if allowed.include?(keys)

      raise DeclarationError, "contract predicate must take the method parameters"
    end

    def validate_mixed_predicate!(kinds, parameters, postcondition)
      mixed = kinds.all? { |kind, _| [:req, :opt, :key, :keyreq].include?(kind) }
      raise DeclarationError, "contract predicate must take the method parameters" unless mixed

      positional = parameters.select { |kind, _| [:req, :opt].include?(kind) }.map(&:last)
      keywords = parameters.select { |kind, _| [:key, :keyreq].include?(kind) }.map(&:last)
      keywords << :result if postcondition
      predicate_positionals = kinds.select { |kind, _| [:req, :opt].include?(kind) }.map(&:last)
      predicate_keywords = kinds.select { |kind, _| [:key, :keyreq].include?(kind) }.map(&:last)
      allowed_keywords = postcondition && snapshot? ? [keywords, keywords + [:before]] : [keywords]
      return if predicate_positionals == positional && allowed_keywords.include?(predicate_keywords)

      raise DeclarationError, "contract predicate must take the method parameters"
    end

    def check_before(receiver, name, args)
      input_types&.values&.zip(args)&.each_with_index do |(type, value), index|
        raise PreconditionError, "#{name}: input #{index + 1} must be #{type}" unless type === value
      end
      preconditions.each_with_index do |predicate, index|
        unless receiver.instance_exec(*args, &predicate)
          raise PreconditionError, "#{name}: precondition #{index + 1} failed"
        end
      end
    end

    def check_after(receiver, name, args, result)
      if return_type && !(return_type === result)
        raise PostconditionError, "#{name}: result must be #{return_type}"
      end
      postconditions.each_with_index do |predicate, index|
        unless receiver.instance_exec(*args, result, &predicate)
          raise PostconditionError, "#{name}: postcondition #{index + 1} failed"
        end
      end
    end

    def check_before_shaped(receiver, name, args, parameters)
      input_types&.values&.zip(args)&.each_with_index do |(type, value), index|
        raise PreconditionError, "#{name}: input #{index + 1} must be #{type}" unless type === value
      end
      preconditions.each_with_index do |predicate, index|
        unless invoke_precondition(receiver, predicate, args, parameters)
          raise PreconditionError, "#{name}: precondition #{index + 1} failed"
        end
      end
    end

    def check_after_shaped(receiver, name, args, result, parameters)
      if return_type && !(return_type === result)
        raise PostconditionError, "#{name}: result must be #{return_type}"
      end
      postconditions.each_with_index do |predicate, index|
        unless invoke_postcondition(receiver, predicate, args, parameters, result)
          raise PostconditionError, "#{name}: postcondition #{index + 1} failed"
        end
      end
    end

    def guard_passes?(receiver, args, parameters = nil)
      return true unless @guard_predicate
      return !!receiver.instance_exec(&@guard_predicate) if @guard_predicate.parameters.empty?
      return !!invoke_shaped_predicate(receiver, @guard_predicate, args, parameters, false, nil) if parameters

      !!receiver.instance_exec(*args, &@guard_predicate)
    end

    def capture_snapshot(receiver, args, parameters = nil)
      return nil unless @snapshot_capture
      return receiver.instance_exec(&@snapshot_capture) if @snapshot_capture.parameters.empty?
      return invoke_shaped_predicate(receiver, @snapshot_capture, args, parameters, false, nil) if parameters

      receiver.instance_exec(*args, &@snapshot_capture)
    end

    def check_after_stateful(receiver, name, args, result, before, parameters = nil)
      if return_type && !(return_type === result)
        raise PostconditionError, "#{name}: result must be #{return_type}"
      end
      postconditions.each_with_index do |predicate, index|
        passed = invoke_stateful_postcondition(receiver, predicate, args, result, before, parameters)
        next if passed

        raise PostconditionError, "#{name}: postcondition #{index + 1} failed"
      end
    end

    def invoke_stateful_postcondition(receiver, predicate, args, result, before, parameters)
      uses_before = snapshot? && predicate_uses_before?(predicate, args.length)
      return invoke_shaped_predicate(receiver, predicate, args, parameters, true, result, before, uses_before) if parameters
      return receiver.instance_exec(*args, result, before, &predicate) if uses_before

      receiver.instance_exec(*args, result, &predicate)
    end

    def predicate_uses_before?(predicate, arg_count)
      params = predicate.parameters
      return params.any? { |kind, name| [:key, :keyreq].include?(kind) && name == :before } if params.any? { |kind, _| [:key, :keyreq].include?(kind) }

      params.length == arg_count + 2
    end

    def invoke_precondition(receiver, predicate, args, parameters)
      invoke_shaped_predicate(receiver, predicate, args, parameters, false, nil)
    end

    def invoke_postcondition(receiver, predicate, args, parameters, result)
      invoke_shaped_predicate(receiver, predicate, args, parameters, true, result)
    end

    def invoke_shaped_predicate(receiver, predicate, args, parameters, postcondition, result, before = nil, include_before = false)
      visible = parameters.reject { |kind, _| kind == :block }
      return invoke_keyword_shaped_predicate(receiver, predicate, args, visible, postcondition, result, before, include_before) if predicate.parameters.any? { |kind, _| [:key, :keyreq].include?(kind) }
      return receiver.instance_exec(*args, result, before, &predicate) if postcondition && include_before
      return receiver.instance_exec(*args, result, &predicate) if postcondition

      receiver.instance_exec(*args, &predicate)
    end

    def invoke_keyword_shaped_predicate(receiver, predicate, args, visible, postcondition, result, before, include_before)
      names = visible.map(&:last)
      values = names.zip(args).to_h
      extra = {}
      extra[:result] = result if postcondition
      extra[:before] = before if postcondition && include_before
      return receiver.instance_exec(**values.merge(extra), &predicate) if keyword_predicate?(predicate)

      positional = visible.select { |kind, _| [:req, :opt].include?(kind) }.map { |_, name| values[name] }
      keywords = visible.select { |kind, _| [:key, :keyreq].include?(kind) }.to_h { |_, name| [name, values[name]] }
      receiver.instance_exec(*positional, **keywords.merge(extra), &predicate)
    end

    def keyword_predicate?(predicate)
      parameters = predicate.parameters
      parameters.any? && parameters.all? { |kind, _| [:key, :keyreq].include?(kind) }
    end
  end

  # The runtime-only gem defaults to an inert DSL. Configuration is sampled
  # when a class or module first extends Trustmark (or a named scope), not on
  # every invocation.
  @scope_mutex = Mutex.new
  @scopes = {}
  @scope_modules = {}

  def self.scope(name)
    validate_scope_name!(name)
    @scope_mutex.synchronize do
      @scope_modules[name] ||= build_scope_module(name)
    end
  end

  def self.enabled?(scope = nil)
    return @checks_enabled == true if scope.nil?

    validate_scope_name!(scope)
    @scopes[scope] == true
  end

  def self.enable!(scope = nil)
    return @checks_enabled = true if scope.nil?

    validate_scope_name!(scope)
    @scopes[scope] = true
  end

  def self.disable!(scope = nil)
    return @checks_enabled = false if scope.nil?

    validate_scope_name!(scope)
    @scopes[scope] = false
  end

  # Full Trustmark retains its original checked-by-default behavior unless
  # the application has explicitly selected a runtime mode.
  def self.enable_by_default!
    @checks_enabled = true if @checks_enabled.nil?
  end

  def self.extended(base)
    apply_mode(base, enabled?, extension: self)
  end

  def self.apply_mode(base, enabled, extension:)
    return if base.instance_variable_defined?(:@trustmark_mode_selected)

    base.instance_variable_set(:@trustmark_mode_selected, enabled)
    base.instance_variable_set(:@trustmark_extension, extension)
    target = enabled ? CheckedDSL : DisabledDSL
    return base.extend(target) unless base.is_a?(target)

    override = build_dsl_override(enabled)
    base.extend(override)
    target.attach_to(base)
  end

  def self.build_dsl_override(enabled)
    return build_checked_override if enabled

    Module.new do
      def contract(&definition) = nil
      def invariant(&definition) = nil
      def trustmark_enabled? = false
      def trustmark_contracts = DisabledDSL::EMPTY_CONTRACTS
      def trustmark_invariants = DisabledDSL::EMPTY_INVARIANTS
    end
  end
  private_class_method :build_dsl_override

  def self.build_checked_override
    Module.new do
      def contract(&definition) = CheckedDSL.instance_method(:contract).bind_call(self, &definition)
      def invariant(&definition) = CheckedDSL.instance_method(:invariant).bind_call(self, &definition)
      def trustmark_enabled? = true
      def trustmark_contracts = CheckedDSL.instance_method(:trustmark_contracts).bind_call(self)
      def trustmark_invariants = CheckedDSL.instance_method(:trustmark_invariants).bind_call(self)
    end
  end
  private_class_method :build_checked_override

  def self.validate_scope_name!(name)
    raise ArgumentError, "Trustmark scope name must be a Symbol, got #{name.inspect}" unless name.is_a?(Symbol)
  end
  private_class_method :validate_scope_name!

  def self.build_scope_module(name)
    mod = Module.new
    mod.define_singleton_method(:trustmark_scope_name) { name }
    mod.define_singleton_method(:extended) { |base| Trustmark.apply_mode(base, Trustmark.enabled?(name), extension: self) }
    mod.define_singleton_method(:inspect) { "Trustmark.scope(#{name.inspect})" }
    mod.define_singleton_method(:to_s) { inspect }
    mod
  end
  private_class_method :build_scope_module

  module DisabledDSL
    EMPTY_CONTRACTS = {}.freeze
    EMPTY_INVARIANTS = [].freeze

    def self.extended(base)
      attach_to(base)
    end

    def self.attach_to(base)
      return unless base.is_a?(Module)
      return if base.singleton_class?

      singleton = base.singleton_class
      extension = base.instance_variable_get(:@trustmark_extension) || Trustmark
      Trustmark.apply_mode(singleton, false, extension: extension)
    end

    # Do not evaluate the declaration or install method-definition hooks.
    def contract(&definition)
      nil
    end

    def invariant(&definition)
      nil
    end

    def trustmark_enabled? = false

    def trustmark_contracts
      EMPTY_CONTRACTS
    end

    def trustmark_invariants
      EMPTY_INVARIANTS
    end
  end
  private_constant :DisabledDSL

  module CheckedDSL
    def self.extended(base)
      attach_to(base)
    end

    def self.attach_to(base)
      hook = Module.new do
        def method_added(name)
          return super unless trustmark_enabled?

          unless instance_variable_get(:@trustmark_wrapping)
            unless instance_variable_get(:@trustmark_resolving_sig)
              contracts = instance_variable_get(:@trustmark_contracts) || {}
              if instance_variable_get(:@trustmark_pending) || contracts[name]
                Trustmark::Internal.remember_redefined_method(self, name)
                Trustmark::Internal.remember_signature(self, name)
                Trustmark::Internal.restore_redefined_method(self, name)
                Trustmark::Internal.remember_user_method(self, name)
                Trustmark::Internal.reject_pending_signed_prepend!(self, name)
              end
            end
          end
          super
        end

        def singleton_method_added(name)
          return super unless trustmark_enabled?

          unless instance_variable_get(:@trustmark_wrapping) || instance_variable_get(:@trustmark_resolving_sig)
            singleton = singleton_class
            unless singleton.instance_variable_get(:@trustmark_wrapping) || singleton.instance_variable_get(:@trustmark_resolving_sig)
              pending = instance_variable_get(:@trustmark_pending) || singleton.instance_variable_get(:@trustmark_pending)
              contracts = singleton.instance_variable_get(:@trustmark_contracts) || {}
              if pending || contracts[name]
                Trustmark::Internal.remember_redefined_method(singleton, name)
                Trustmark::Internal.remember_signature(singleton, name)
                Trustmark::Internal.restore_redefined_method(singleton, name)
                Trustmark::Internal.remember_user_method(singleton, name)
                Trustmark::Internal.reject_pending_signed_prepend!(singleton, name)
              end
            end
          end
          super
        end
      end
      base.singleton_class.prepend(hook)
      Internal.attach(base)
      Internal.prepare_class_methods(base)
    end

    def extend(*modules)
      result = super
      return result unless is_a?(Module) && trustmark_enabled?

      Internal.on_ancestors_changed(singleton_class, modules)
      return result unless modules.any? { |mod| mod.name == "T::Sig" } && !@trustmark_reordering

      @trustmark_reordering = true
      inherited = ancestors.find { |mod| mod.instance_variable_defined?(:@trustmark_extension) }
      extension = instance_variable_get(:@trustmark_extension) || inherited&.instance_variable_get(:@trustmark_extension) || Trustmark
      Trustmark.apply_mode(self, true, extension: extension) unless instance_variable_defined?(:@trustmark_mode_selected)
      extend(extension)
      @trustmark_reordering = false
      result
    end

    def include(*modules)
      result = super
      Internal.on_ancestors_changed(self, modules) if is_a?(Module) && trustmark_enabled?
      result
    end

    def prepend(*modules)
      result = super
      Internal.on_ancestors_changed(self, modules) if is_a?(Module) && trustmark_enabled?
      result
    end

    def included(*args, &block)
      result = super
      Internal.on_module_hook(args, self) if trustmark_enabled?
      result
    end

    def prepended(*args, &block)
      result = super
      Internal.on_module_hook(args, self) if trustmark_enabled?
      result
    end

    def extended(*args, &block)
      result = super
      Internal.on_extended_hook(args, self) if trustmark_enabled?
      result
    end

    def contract(&definition)
      raise DeclarationError, "contract needs a block" unless definition
      raise DeclarationError, "previous contract has no method" if @trustmark_pending

      @trustmark_pending = Contract.new(&definition)
      nil
    end

    def invariant(&definition)
      raise DeclarationError, "invariant needs a block" unless definition
      raise DeclarationError, "cannot declare invariant while a contract is pending" if @trustmark_pending

      invariants = (@trustmark_invariants ||= [])
      invariants << Invariant.new(&definition)
      Internal.register_invariant_owner(self)
      nil
    end

    def trustmark_enabled? = true

    def class_eval(*args, &block)
      MethodShape.begin_eval_call(:class_eval, args.first.is_a?(String), caller_locations(1, 1)&.first)
      begin
        super
      ensure
        MethodShape.end_eval_call
      end
    end

    def module_eval(*args, &block)
      MethodShape.begin_eval_call(:module_eval, args.first.is_a?(String), caller_locations(1, 1)&.first)
      begin
        super
      ensure
        MethodShape.end_eval_call
      end
    end

    def trustmark_contracts
      (@trustmark_contracts || {}).dup.freeze
    end

    def trustmark_invariants
      (@trustmark_invariants || []).dup.freeze
    end

    private

    # Class methods (`def self.x` and `class << self`) receive a pending
    # contract. A singleton method with no contract is left unchanged.
    def singleton_method_added(name)
      super
      Internal.on_singleton_method_added(self, name) if trustmark_enabled?
    end

    def method_added(name)
      super
      Internal.on_method_added(self, name) if trustmark_enabled?
    end
  end
  private_constant :CheckedDSL
end
