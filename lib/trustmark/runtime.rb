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

      preconditions.each { |predicate| validate_predicate!(predicate, parameters, false) }
      postconditions.each { |predicate| validate_predicate!(predicate, parameters, true) }
    end

    def validate_predicate!(predicate, parameters, postcondition)
      names = parameters.map(&:last)
      kinds = predicate.parameters
      if kinds.all? { |kind, _| [:req, :opt].include?(kind) }
        count = names.length + (postcondition ? 1 : 0)
        unless kinds.length == count
          raise DeclarationError, "contract predicate must take exactly #{count} positional arguments"
        end
        return
      end

      expected = names + (postcondition ? [:result] : [])
      keys = kinds.map(&:last)
      method_keywords = parameters.any? { |kind, _| [:key, :keyreq].include?(kind) }
      if kinds.all? { |kind, _| [:key, :keyreq].include?(kind) }
        unless method_keywords && keys == expected
          raise DeclarationError, "contract predicate must take the method parameters"
        end
        return
      end

      positional = parameters.select { |kind, _| [:req, :opt].include?(kind) }.map(&:last)
      keywords = parameters.select { |kind, _| [:key, :keyreq].include?(kind) }.map(&:last)
      keywords << :result if postcondition
      predicate_positionals = kinds.select { |kind, _| [:req, :opt].include?(kind) }.map(&:last)
      predicate_keywords = kinds.select { |kind, _| [:key, :keyreq].include?(kind) }.map(&:last)
      mixed = kinds.all? { |kind, _| [:req, :opt, :key, :keyreq].include?(kind) }
      unless method_keywords && mixed && predicate_positionals == positional && predicate_keywords == keywords
        raise DeclarationError, "contract predicate must take the method parameters"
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

    def invoke_precondition(receiver, predicate, args, parameters)
      invoke_shaped_predicate(receiver, predicate, args, parameters, false, nil)
    end

    def invoke_postcondition(receiver, predicate, args, parameters, result)
      invoke_shaped_predicate(receiver, predicate, args, parameters, true, result)
    end

    def invoke_shaped_predicate(receiver, predicate, args, parameters, postcondition, result)
      visible = parameters.reject { |kind, _| kind == :block }
      if predicate.parameters.any? { |kind, _| [:key, :keyreq].include?(kind) }
        names = visible.map(&:last)
        values = names.zip(args).to_h
        if keyword_predicate?(predicate)
          values[:result] = result if postcondition
          receiver.instance_exec(**values, &predicate)
        else
          positional = visible.select { |kind, _| [:req, :opt].include?(kind) }.map { |_, name| values[name] }
          keywords = visible.select { |kind, _| [:key, :keyreq].include?(kind) }.to_h { |_, name| [name, values[name]] }
          keywords[:result] = result if postcondition
          receiver.instance_exec(*positional, **keywords, &predicate)
        end
      elsif postcondition
        receiver.instance_exec(*args, result, &predicate)
      else
        receiver.instance_exec(*args, &predicate)
      end
    end

    def keyword_predicate?(predicate)
      parameters = predicate.parameters
      parameters.any? && parameters.all? { |kind, _| [:key, :keyreq].include?(kind) }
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

    def self.extended(base)
      return unless base.is_a?(Module)
      return if base.singleton_class?

      singleton = base.singleton_class
      singleton.extend(Trustmark) unless singleton.instance_variable_defined?(:@trustmark_mode_selected)
    end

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
      return result unless is_a?(Module)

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

    # Class methods (`def self.x` and `class << self`) receive a pending
    # contract. A singleton method with no contract is left unchanged.
    def singleton_method_added(name)
      super
      Internal.on_singleton_method_added(self, name)
    end

    def method_added(name)
      super
      Internal.on_method_added(self, name)
    end
  end
  private_constant :CheckedDSL
end
