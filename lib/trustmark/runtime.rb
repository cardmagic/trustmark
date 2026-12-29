# frozen_string_literal: true

require_relative "version"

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

    # Refuse a contracted singleton method explicitly, rather than accidentally
    # binding the declaration to a subsequent instance method.
    def singleton_method_added(name)
      return if @trustmark_wrapping

      if @trustmark_pending
        @trustmark_pending = nil
        begin
          @trustmark_wrapping = true
          singleton_class.send(:define_method, name) do |*|
            raise DeclarationError, "Trustmark does not support singleton methods"
          end
        ensure
          @trustmark_wrapping = false
        end
        raise DeclarationError, "Trustmark does not support singleton methods"
      end
      super
    end

    def method_added(name)
      return if @trustmark_wrapping

      @trustmark_contracts ||= {}
      definition = @trustmark_pending || @trustmark_contracts[name]
      @trustmark_pending = nil

      if definition
        original = instance_method(name)
        visibility = if private_method_defined?(name)
          :private
        elsif protected_method_defined?(name)
          :protected
        else
          :public
        end
        arity = original.parameters.length

        begin
          @trustmark_wrapping = true
          begin
            definition.validate!(original.parameters)
          rescue DeclarationError => error
            message = error.message
            define_method(name) { |*| raise DeclarationError, message }
            send(visibility, name)
            raise
          end
          @trustmark_contracts[name] = definition
          define_method(name) do |*args, **keywords, &block|
            unless keywords.empty? && args.length == arity
              raise ArgumentError, "#{name}: expected #{arity} positional arguments"
            end
            definition.check_before(self, name, args)
            result = original.bind_call(self, *args, &block)
            definition.check_after(self, name, args, result)
            result
          end
          send(visibility, name)
        ensure
          @trustmark_wrapping = false
        end
      end
      super
    end
  end
  private_constant :CheckedDSL
end
