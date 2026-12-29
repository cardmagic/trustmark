# frozen_string_literal: true

module Trustmark
  # Isolates the optional sorbet-runtime integration. Public lookups use
  # T::Utils. The remaining private calls are limited to this adapter:
  # pending declaration state, and whether a method already has a sig block.
  module SorbetAdapter
    module_function

    def loaded?
      defined?(::T::Sig) && defined?(::T::Utils)
    end

    def signature_for_method(method)
      return unless loaded?

      ::T::Utils.signature_for_method(method)
    rescue RuntimeError
      nil
    end

    # Sorbet records a failed sig evaluation and refuses the next successful
    # one. A forward constant can raise on the first call and exist later, so
    # Trustmark clears that flag before retrying resolution.
    def consume_sig_wrapper(owner, name)
      return unless defined?(::T::Private::Methods)

      key = "#{owner.object_id}##{name}"
      ::T::Private::Methods.instance_variable_get(:@sig_wrappers)&.delete(key)
    end

    def drop_sig_wrapper(owner, name)
      return unless defined?(::T::Private::Methods)

      key = "#{owner.object_id}##{name}"
      ::T::Private::Methods.instance_variable_get(:@sig_wrappers)&.delete(key)
    end

    def clear_failed_sig(owner, name)
      return unless defined?(::T::Private::Methods)

      methods = ::T::Private::Methods
      raised = methods.instance_variable_get(:@sigs_that_raised)
      return unless raised

      key = "#{owner.object_id}##{name}"
      raised.delete(key)
    end

    def signature_for_instance_method(owner, name)
      return unless loaded?

      stored = (owner.instance_variable_get(:@trustmark_user_methods) || {})[name]
      method = owner.instance_method(name)
      wrapper = owner.instance_variable_get(:@trustmark_wrapper_module)
      while method && wrapper && method.owner.equal?(wrapper)
        method = method.super_method
      end
      signature = signature_for_method(stored) if stored && stored.parameters.none? { |kind, _| kind == :rest }
      if signature.nil? && method && method.parameters.none? { |kind, _| kind == :rest }
        signature = signature_for_method(method)
      end
      return signature if signature
      return unless defined?(::T::Private::Methods)

      ::T::Private::Methods.instance_variable_get(:@signatures_by_method)&.each_value do |candidate|
        return candidate if candidate.method_name == name && candidate.method.owner.equal?(owner)
      end
      nil
    rescue StandardError
      nil
    end

    def wrap_method(mod, signature, method)
      return unless loaded? && ::T::Utils.respond_to?(:wrap_method_with_call_validation_if_needed)

      ::T::Utils.wrap_method_with_call_validation_if_needed(mod, signature, method)
    end

    def sig_proc(owner, name)
      declaration = pending_declaration
      return unless declaration
      return unless declaration.mod.equal?(owner) || declaration.mod.equal?(owner.singleton_class)
      return unless declaration.method_name.nil? || declaration.method_name == name

      sig_state = declaration.sig_state
      sig_state if sig_state.is_a?(Proc)
    end

    def pending_declaration
      return unless defined?(::T::Private::DeclState)

      state = ::T::Private::DeclState.current
      state.active_declaration || state.previous_declaration
    end

    def consume_pending_declaration
      return unless defined?(::T::Private::DeclState)

      state = ::T::Private::DeclState.current
      state.consume! if state.respond_to?(:consume!)
    end

    def without_method_hooks
      state = defined?(::T::Private::DeclState) ? ::T::Private::DeclState.current : nil
      if state.respond_to?(:without_on_method_added)
        state.without_on_method_added { yield }
      else
        yield
      end
    end

    def method_has_sig?(method)
      return false unless defined?(::T::Private::Methods)

      key = ::T::Private::Methods.send(:method_to_key, method)
      ::T::Private::Methods.send(:has_sig_block_for_key, key)
    rescue StandardError
      false
    end

    def void_return?(signature)
      signature.respond_to?(:return_type) && defined?(::T::Private::Types::Void) && signature.return_type.is_a?(::T::Private::Types::Void)
    end
  end
end
