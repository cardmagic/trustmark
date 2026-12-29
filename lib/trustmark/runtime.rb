# frozen_string_literal: true

require_relative "version"

module Trustmark
  SOURCE = File.expand_path(__FILE__)
  SAFE_PARAMETER_NAME = /\A[_\p{L}][_\p{L}\p{N}]*\z/
  private_constant :SOURCE, :SAFE_PARAMETER_NAME
end

require_relative "sorbet_adapter"
require_relative "internal"

# Runtime contracts for methods. Formal proof is a separate, optional check.
module Trustmark
  class DeclarationError < StandardError; end
  class Violation < StandardError; end
  class PreconditionError < Violation; end
  class PostconditionError < Violation; end

  class Contract
    attr_reader :input_types, :return_type, :preconditions, :postconditions

    def initialize(&definition)
      @preconditions = []
      @postconditions = []
      @pure = false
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
      @pure = true
    end

    def validate!(parameters)
      unless parameters.all? { |kind, _| kind == :req }
        raise DeclarationError, "Trustmark supports required positional parameters only"
      end

      names = parameters.map(&:last)
      if input_types && input_types.keys != names
        raise DeclarationError, "inputs must match method parameter names and order"
      end

      [[preconditions, names.length], [postconditions, names.length + 1]].each do |predicates, count|
        predicates.each do |predicate|
          unless predicate.parameters.length == count &&
              predicate.parameters.all? { |kind, _| [:req, :opt].include?(kind) }
            raise DeclarationError, "contract predicate must take exactly #{count} positional arguments"
          end
        end
      end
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
  end

  # The runtime-only gem defaults to an inert DSL. Configuration is sampled
  # when a class or module first extends Trustmark, not on every invocation.
  def self.enabled?
    @checks_enabled == true
  end

  def self.enable!
    @checks_enabled = true
  end

  def self.disable!
    @checks_enabled = false
  end

  # Full Trustmark retains its original checked-by-default behavior unless
  # the application has explicitly selected a runtime mode.
  def self.enable_by_default!
    @checks_enabled = true if @checks_enabled.nil?
  end

  def self.extended(base)
    return if base.instance_variable_defined?(:@trustmark_mode_selected)

    base.instance_variable_set(:@trustmark_mode_selected, enabled?)
    base.extend(enabled? ? CheckedDSL : DisabledDSL)
  end

  module DisabledDSL
    EMPTY_CONTRACTS = {}.freeze

    # Do not evaluate the declaration or install method-definition hooks.
    def contract(&definition)
      nil
    end

    def trustmark_enabled? = false

    def trustmark_contracts
      EMPTY_CONTRACTS
    end
  end
  private_constant :DisabledDSL

  module CheckedDSL
    def self.extended(base)
      hook = Module.new do
        def method_added(name)
          unless instance_variable_get(:@trustmark_resolving_sig) || instance_variable_get(:@trustmark_aliasing) || instance_variable_get(:@trustmark_wrapping)
            Trustmark::Internal.apply_send_visibility(self, name)
            Trustmark::Internal.remember_user_method(self, name)
            Trustmark::Internal.remove_wrapper(self, name)
            Trustmark::Internal.reject_pending_signed_prepend!(self, name)
          end
          super
        end

        def prepend(*modules)
          result = super
          Trustmark::Internal.invalidate_prepend(self)
          result
        end

        def send(name, *args, **kwargs, &block)
          if args.empty? && kwargs.empty? && block.nil? && %i[private protected public].include?(name.to_sym)
            instance_variable_set(:@trustmark_send_visibility, name.to_sym)
            return self
          end

          result = super
          Trustmark::Internal.remirror_visibility_call(self, name, args)
          result
        end
        alias_method :__send__, :send

        def public_send(name, ...)
          result = super
          Trustmark::Internal.remirror_visibility_call(self, name, nil)
          result
        end

        def class_eval(...)
          result = super
          Trustmark::Internal.sync_contracted_visibility(self)
          result
        end

        def module_eval(...)
          result = super
          Trustmark::Internal.sync_contracted_visibility(self)
          result
        end

        def private_class_method(*names)
          result = super
          Trustmark::Internal.remirror_named_singleton(self, names)
          result
        end

        def private_method_defined?(name, inherit = true)
          Trustmark::Internal.sync_visibility_query(self)
          super
        end

        def public_method_defined?(name, inherit = true)
          Trustmark::Internal.sync_visibility_query(self)
          super
        end

        def protected_method_defined?(name, inherit = true)
          Trustmark::Internal.sync_visibility_query(self)
          super
        end
      end
      base.singleton_class.prepend(hook)
      Internal.attach(base)
    end

    def extend(*modules)
      result = super
      if ancestors.include?(Trustmark) && modules.any? { |mod| mod.name == "T::Sig" } && !@trustmark_reordering
        @trustmark_reordering = true
        extend(Trustmark)
        @trustmark_reordering = false
      end
      result
    end

    def contract(&definition)
      raise DeclarationError, "contract needs a block" unless definition
      raise DeclarationError, "previous contract has no method" if @trustmark_pending

      @trustmark_pending = Contract.new(&definition)
      nil
    end

    def trustmark_enabled? = true

    def trustmark_contracts
      (@trustmark_contracts || {}).dup.freeze
    end

    private

    def alias_method(new_name, old_name)
      @trustmark_aliasing = true
      result = super
      Internal.rebind_alias(self, result)
      result
    ensure
      @trustmark_aliasing = false
    end

    # Refuse a contracted singleton method explicitly, rather than accidentally
    # binding the declaration to a subsequent instance method.
    def singleton_method_added(name)
      super
      Internal.on_singleton_method_added(self, name)
    end

    def method_added(name)
      return if @trustmark_resolving_sig
      return if @trustmark_aliasing

      Internal.remove_wrapper(self, name)
      super
      Internal.on_method_added(self, name)
    end
  end
  private_constant :CheckedDSL
end
