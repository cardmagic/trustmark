# frozen_string_literal: true

module Trustmark
  # Implementation helpers. User classes never receive these methods.
  module Internal
    PRIVATE_DEFINED = Module.instance_method(:private_method_defined?)
    PROTECTED_DEFINED = Module.instance_method(:protected_method_defined?)
    PUBLIC_DEFINED = Module.instance_method(:public_method_defined?)
    SOURCE = Trustmark.const_get(:SOURCE)
    PARAMETER_NAME = Trustmark.const_get(:SAFE_PARAMETER_NAME)

    def attach(owner)
      owner.instance_variable_set(:@trustmark_contracts, owner.instance_variable_get(:@trustmark_contracts) || {})
    end

    def wrapper_current?(owner, name)
      state = (owner.instance_variable_get(:@trustmark_wrapper_state) || {})[name]
      wrapper = state && state[:wrapper]
      return false unless wrapper

      owner.instance_method(name) == wrapper
    rescue NameError
      false
    end

    def sorbet_replacement?(owner, name)
      return false unless SorbetAdapter.loaded?
      return false unless (owner.instance_variable_get(:@trustmark_contracts) || {})[name]
      return false if owner.instance_variable_get(:@trustmark_pending)

      method = owner_implementation(owner, name)
      parameters = method.parameters
      return false unless parameters.any? { |kind, _| kind == :rest } && parameters.any? { |kind, _| kind == :keyrest }

      stored = (owner.instance_variable_get(:@trustmark_user_methods) || {})[name]
      previous = owner.instance_variable_get(:@trustmark_seen_user_location) || {}
      current = stored&.source_location
      unchanged = current && previous[name] == current
      previous[name] = current
      owner.instance_variable_set(:@trustmark_seen_user_location, previous)
      unchanged
    rescue NameError
      false
    end

    def on_method_added(owner, name)
      if owner.instance_variable_get(:@trustmark_wrapping)
        pending = owner.instance_variable_get(:@trustmark_rewrap) || {}
        pending[name] = true unless name.to_s.start_with?("__trustmark_")
        owner.instance_variable_set(:@trustmark_rewrap, pending)
        return
      end
      return if name.to_s.start_with?("__trustmark_")

      contracts = owner.instance_variable_get(:@trustmark_contracts) || {}
      owner.instance_variable_set(:@trustmark_contracts, contracts)
      if alias_method?(owner, name)
        definition = contracts[name]
        if definition
          remember_user_method(owner, name)
          install(owner, name, definition)
        end
        return
      end

      pending = owner.instance_variable_get(:@trustmark_pending)
      definition = pending || contracts[name]
      owner.instance_variable_set(:@trustmark_pending, nil) if pending
      if definition
        remember_user_method(owner, name)
        install(owner, name, definition)
      end
      wrap_module_function(owner, name)
      ensure_wrapped(owner, name)
      flush_rewrap(owner)
    end

    def flush_rewrap(owner)
      pending = owner.instance_variable_get(:@trustmark_rewrap)
      return if pending.nil? || pending.empty?
      return if owner.instance_variable_get(:@trustmark_wrapping)

      owner.instance_variable_set(:@trustmark_rewrap, {})
      pending.each_key { |name| ensure_wrapped(owner, name) }
    end

    def ensure_wrapped(owner, name)
      return if owner.instance_variable_get(:@trustmark_wrapping)
      return if wrapper_current?(owner, name)

      definition = (owner.instance_variable_get(:@trustmark_contracts) || {})[name]
      return unless definition
      install(owner, name, definition)
    end

    def remember_redefined_method(owner, name)
      method = owner.instance_method(name)
      4.times do
        location = method&.source_location&.first.to_s
        break if method && !location.include?("sorbet-runtime") && !location.include?("call_validation")

        method = method&.super_method
      end
      location = method&.source_location&.first.to_s
      return unless method && !location.include?("sorbet-runtime") && !location.include?("call_validation")

      owner.instance_variable_set(:@trustmark_redefined_method, method)
      methods = owner.instance_variable_get(:@trustmark_user_methods) || {}
      methods[name] = method
      owner.instance_variable_set(:@trustmark_user_methods, methods)
    rescue NameError
      nil
    end

    def restore_redefined_method(owner, name)
      method = owner.instance_variable_get(:@trustmark_redefined_method)
      owner.instance_variable_set(:@trustmark_redefined_method, nil)
      return unless method
      return if SorbetAdapter.sig_proc(owner, name)
      return if owner.instance_method(name).source_location == method.source_location

      owner.instance_variable_set(:@trustmark_wrapping, true)
      Module.instance_method(:define_method).bind_call(owner, name, method)
    ensure
      owner.instance_variable_set(:@trustmark_wrapping, false)
      flush_rewrap(owner)
    end

    def preserve_signature_after_redefinition(owner, name, state)
      return if state[:signature]

      original = state[:original_method]
      return unless original && original.parameters.none? { |kind, _| kind == :rest }

      current = owner_implementation(owner, name)
      owner.instance_variable_set(:@trustmark_resolving_sig, true)
      signature = SorbetAdapter.signature_for_method(original)
      owner.instance_variable_set(:@trustmark_resolving_sig, false)
      return unless signature

      if owner_implementation(owner, name).source_location != current.source_location
        owner.instance_variable_set(:@trustmark_wrapping, true)
        Module.instance_method(:define_method).bind_call(owner, name, current)
        owner.instance_variable_set(:@trustmark_wrapping, false)
        flush_rewrap(owner)
      end
      state[:signature] = signature
    rescue StandardError
      nil
    end

    def remember_signature(owner, name)
      state = (owner.instance_variable_get(:@trustmark_wrapper_state) || {})[name]
      return unless state&.[](:signed)

      signature = state[:signature]
      original = state[:original_method]
      if signature.nil? && original && original.parameters.none? { |kind, _| [:rest, :keyrest].include?(kind) }
        owner.instance_variable_set(:@trustmark_resolving_sig, true)
        begin
          signature = SorbetAdapter.signature_for_method(original)
        rescue RuntimeError
          signature = nil
        end
      end
      owner.instance_variable_set(:@trustmark_pending_signature, signature)
    rescue StandardError
      nil
    ensure
      owner.instance_variable_set(:@trustmark_resolving_sig, false)
    end

    def remember_user_method(owner, name)
      method = owner.instance_method(name)
      while method && !method.owner.equal?(owner)
        method = method.super_method
      end
      return unless method && method.owner.equal?(owner)
      return if wrapper_current?(owner, name) && owner.instance_method(name) == method

      location = method.source_location&.first.to_s
      return if location.include?("/sorbet-runtime-") || wrapper_current?(owner, name)

      methods = owner.instance_variable_get(:@trustmark_user_methods) || {}
      methods[name] = method
      owner.instance_variable_set(:@trustmark_user_methods, methods)
      state = owner.instance_variable_get(:@trustmark_wrapper_state)
      state[name][:validator] = nil if state && state[name]
    rescue NameError
      nil
    end

    def on_singleton_method_added(owner, name)
      return if owner.instance_variable_get(:@trustmark_wrapping)
      return if owner.singleton_class.instance_variable_get(:@trustmark_wrapping)
      if PRIVATE_DEFINED.bind_call(owner, name, false) && PUBLIC_DEFINED.bind_call(owner.singleton_class, name)
        wrap_module_function(owner, name)
        return
      end
      return unless owner.instance_variable_get(:@trustmark_pending)

      owner.instance_variable_set(:@trustmark_pending, nil)
      SorbetAdapter.consume_pending_declaration
      owner.singleton_class.send(:define_method, name) { |*| raise DeclarationError, "Trustmark does not support singleton methods" }
      raise DeclarationError, "Trustmark does not support singleton methods"
    end

    def install(owner, name, definition)
      return if owner.instance_variable_get(:@trustmark_installing)

      owner.instance_variable_set(:@trustmark_installing, true)
      current = owner.instance_method(name)
      sig_proc = SorbetAdapter.sig_proc(owner, name)
      previous = (owner.instance_variable_get(:@trustmark_wrapper_state) || {})[name]
      signature = previous&.[](:signature)
      signature ||= owner.instance_variable_get(:@trustmark_pending_signature) if previous&.[](:signed) && sig_proc.nil?
      owner.instance_variable_set(:@trustmark_pending_signature, nil)
      if sig_proc
        reject_unpreservable_sig!(sig_proc)
        reject_later_modifiers!(owner, name, sig_proc)
      end

      signed = !sig_proc.nil? || previous&.[](:signed)
      reject_signed_prepend!(owner, name) if signed
      parameters = method_parameters(owner, name, current, sig_proc, signed)
      if signed && parameters.nil?
        raise DeclarationError, "Trustmark cannot recover parameters for a signed contract without method source"
      end
      definition.validate!(parameters.reject { |kind, _| kind == :block })
      install_wrapper(owner, name, definition, parameters, signed)
      state = owner.instance_variable_get(:@trustmark_wrapper_state)[name]
      state[:signature] = sig_proc ? nil : signature
    rescue DeclarationError => error
      fail_closed(owner, name, error)
    ensure
      owner.instance_variable_set(:@trustmark_installing, false)
    end

    def install_wrapper(owner, name, definition, parameters, signed)
      previous = (owner.instance_variable_get(:@trustmark_wrapper_state) || {})[name]
      visibility = preserved_visibility(owner, name, previous)
      names = parameters.filter_map { |kind, parameter| parameter unless kind == :block }
      header, locals, block_name, owner_name = wrapper_header(names)
      args = locals.empty? ? "[]" : "[#{locals.join(", ")}]"
      owner.instance_variable_set(:@trustmark_wrapping, true)
      implementation = current_implementation(owner, name, previous)
      state = owner.instance_variable_get(:@trustmark_wrapper_state) || {}
      previous_original = previous&.[](:original_method)
      original = (owner.instance_variable_get(:@trustmark_user_methods) || {})[name] || previous_original
      state[name] = { definition: definition, signed: signed, validator: nil, parameters: parameters, mutex: Mutex.new, original_method: original, signature: previous&.[](:signature), implementation: implementation, visibility: visibility }
      owner.instance_variable_set(:@trustmark_wrapper_state, state)
      used = locals + [block_name, owner_name]
      definition_name = unused_local("__trustmark_definition", used)
      used << definition_name
      captured_name = unused_local("__trustmark_captured", used)
      used << captured_name
      result_name = unused_local("__trustmark_result", used)
      wrapper_binding = binding
      wrapper_binding.local_variable_set(owner_name.to_sym, owner)
      wrapper_binding.local_variable_set(definition_name.to_sym, definition)
      wrapper_binding.local_variable_set(captured_name.to_sym, implementation)
      call = if signed
        "Trustmark::Internal.invoke(self, #{owner_name}, #{name.inspect}, #{args}, #{block_name}, #{captured_name}, #{definition_name})"
      else
        "#{definition_name}.check_before(self, #{name.inspect}, #{args}); #{result_name} = #{captured_name}.bind_call(self, *#{args}, &#{block_name}); #{definition_name}.check_after(self, #{name.inspect}, #{args}, #{result_name}); #{result_name}"
      end
      wrapper = eval("proc { |#{header}| #{call} }", wrapper_binding, SOURCE, 1)
      SorbetAdapter.without_method_hooks { owner.send(:define_method, name, wrapper) }
      owner.send(visibility, name)
      contracts = owner.instance_variable_get(:@trustmark_contracts) || {}
      owner.instance_variable_set(:@trustmark_contracts, contracts)
      contracts[name] = definition
      state[name][:wrapper] = owner.instance_method(name)
    ensure
      owner.instance_variable_set(:@trustmark_wrapping, false)
      flush_rewrap(owner)
    end

    def preserved_visibility(owner, name, previous)
      current = owner_visibility(owner, name)
      stored = previous && previous[:visibility]
      location = owner.instance_method(name).source_location&.first.to_s
      if stored && stored != :public && current == :public && location.include?("sorbet-runtime")
        stored
      else
        current
      end
    rescue NameError
      :public
    end

    def current_implementation(owner, name, previous)
      return previous[:implementation] if wrapper_current?(owner, name) && previous && previous[:implementation]

      method = owner.instance_method(name)
      while method && method.owner != owner && !method.owner.equal?(owner)
        method = method.super_method
      end
      method || owner.instance_method(name)
    end

    def invoke(receiver, owner, name, args, block, captured, definition = nil)
      state = owner.instance_variable_get(:@trustmark_wrapper_state)[name]
      if definition && state && !state[:implementation].equal?(captured)
        definition.check_before(receiver, name, args)
        result = captured.bind_call(receiver, *args, &block)
        definition.check_after(receiver, name, args, result)
        return result
      end
      state ||= owner.instance_variable_get(:@trustmark_wrapper_state).fetch(name)

      if state[:signed]
        resolving = Thread.current[:trustmark_resolving_signature]
        if resolving && resolving[0].equal?(owner) && resolving[1] == name
          return captured.bind_call(receiver, *args, &block)
        end
        reject_signed_prepend!(owner, name)
        preserve_signature_after_redefinition(owner, name, state)
        validator = state[:validator]
        validator = build_validator(owner, name, state) unless validator.is_a?(UnboundMethod)
        if validator.is_a?(UnboundMethod) && validator.owner.is_a?(Module) && !validator.owner.equal?(owner)
          begin
            return validator.bind_call(receiver, *args, &block)
          ensure
            SorbetAdapter.consume_sig_wrapper(owner, name) if state[:signature]
          end
        end

        return run_contract(receiver, owner, name, args, block) { captured.bind_call(receiver, *args, &block) }
      end

      run_contract(receiver, owner, name, args, block) { captured.bind_call(receiver, *args, &block) }
    end

    def ensure_signature_supported(owner, name, state)
      return if state[:signature_checked]

      state[:mutex].synchronize do
        return if state[:signature_checked]

        owner.instance_variable_set(:@trustmark_resolving_sig, true)
        previous_resolving = Thread.current[:trustmark_resolving_signature]
        Thread.current[:trustmark_resolving_signature] = [owner, name]
        begin
          delay = owner.instance_variable_get(:@trustmark_resolution_delay)
          sleep(delay) if delay
          SorbetAdapter.clear_failed_sig(owner, name)
          signature = SorbetAdapter.signature_for_instance_method(owner, name)
          implementation = (owner.instance_variable_get(:@trustmark_user_methods) || {})[name]
          signature ||= SorbetAdapter.signature_for_method(implementation) if implementation
          signature ||= SorbetAdapter.signature_for_method(owner_implementation(owner, name))
          if signature && unpreservable_signature?(signature)
            raise DeclarationError, "Trustmark supports only a plain params/returns Sorbet sig"
          end
          state[:signature_checked] = true
        ensure
          Thread.current[:trustmark_resolving_signature] = previous_resolving
          owner.instance_variable_set(:@trustmark_resolving_sig, false)
        end
      end
    end

    def run_contract(receiver, owner, name, args, block)
      definition = owner.instance_variable_get(:@trustmark_wrapper_state).fetch(name)[:definition]
      definition.check_before(receiver, name, args)
      result = yield
      definition.check_after(receiver, name, args, result)
      result
    end

    def build_validator(owner, name, state)
      state[:mutex].synchronize do
        return state[:validator] if state[:validator].is_a?(UnboundMethod)

        state[:validator] = :resolving
        state[:resolving_thread] = Thread.current
        owner.instance_variable_set(:@trustmark_resolving_sig, true)
        previous_resolving = Thread.current[:trustmark_resolving_signature]
        Thread.current[:trustmark_resolving_signature] = [owner, name]
        begin
          delay = owner.instance_variable_get(:@trustmark_resolution_delay)
          sleep(delay) if delay
          SorbetAdapter.clear_failed_sig(owner, name)
          implementation = (owner.instance_variable_get(:@trustmark_user_methods) || {})[name]
          signature = SorbetAdapter.signature_for_method(implementation) if implementation && implementation.parameters.none? { |kind, _| [:rest, :keyrest].include?(kind) }
          signature ||= SorbetAdapter.signature_for_instance_method(owner, name)
          signature ||= state[:signature]
          visible = owner.instance_method(name)
          if visible.parameters.none? { |kind, _| [:rest, :keyrest].include?(kind) }
            begin
              ::T::Utils.signature_for_method(visible)
            rescue RuntimeError
              nil
            end
          end
          if signature && unpreservable_signature?(signature)
            raise DeclarationError, "Trustmark supports only a plain params/returns Sorbet sig"
          end
          unless signature
            implementation = (owner.instance_variable_get(:@trustmark_user_methods) || {})[name]
            state[:validator] = nil
            return implementation || owner.instance_method(name)
          end
          state[:signature] = signature

          hidden = Module.new
          names = state[:parameters].filter_map { |kind, parameter| parameter if kind == :req }
          if names.all? { |parameter| parameter && parameter.to_s.match?(PARAMETER_NAME) }
            header = (names + ["&block"]).join(", ")
            list = names.empty? ? "[]" : "[#{names.join(", ")}]"
            wrapper = eval("proc { |#{header}| current = Trustmark::Internal.callable_implementation(owner, #{name.inspect}); Trustmark::Internal.run_contract(self, owner, #{name.inspect}, #{list}, block) { current.bind_call(self, *#{list}, &block) } }", binding, __FILE__, __LINE__)
            hidden.define_method(name, wrapper)
          else
            hidden.define_method(name) do |*args, &block|
              current = Trustmark::Internal.callable_implementation(owner, name)
              Trustmark::Internal.run_contract(self, owner, name, args, block) { current.bind_call(self, *args, &block) }
            end
          end
          SorbetAdapter.wrap_method(hidden, signature, hidden.instance_method(name))
          state[:validator] = hidden.instance_method(name)
        ensure
          Thread.current[:trustmark_resolving_signature] = previous_resolving
          owner.instance_variable_set(:@trustmark_resolving_sig, false)
          state[:resolving_thread] = nil
          state[:validator] = nil if state[:validator] == :resolving
        end
      end
    end

    def callable_implementation(owner, name)
      stored = (owner.instance_variable_get(:@trustmark_user_methods) || {})[name]
      current = owner_implementation(owner, name)
      wrapper = (owner.instance_variable_get(:@trustmark_wrapper_state) || {}).dig(name, :wrapper)
      stored = nil if wrapper && stored == wrapper
      return stored if stored && current.parameters.any? { |kind, _| [:rest, :keyrest].include?(kind) }

      current
    end

    def owner_implementation(owner, name)
      stored = (owner.instance_variable_get(:@trustmark_wrapper_state) || {}).dig(name, :implementation)
      return stored if stored && wrapper_current?(owner, name)

      method = owner.instance_method(name)
      while method && !method.owner.equal?(owner)
        method = method.super_method
      end
      method || owner.instance_method(name)
    end

    def apply_module_function(owner, name)
      return unless owner.method_defined?(name) || owner.private_method_defined?(name)

      implementation = owner_implementation(owner, name)
      singleton = owner.singleton_class
      owner.instance_variable_set(:@trustmark_wrapping, true)
      SorbetAdapter.without_method_hooks { singleton.send(:define_method, name, implementation) }
      singleton.send(:public, name)
      owner.send(:private, name)
      owner.instance_variable_set(:@trustmark_wrapping, false)
      flush_rewrap(owner)

      definition = (owner.instance_variable_get(:@trustmark_contracts) || {})[name]
      unless definition
        singleton.send(:public, name)
        return
      end

      parameters = (owner.instance_variable_get(:@trustmark_wrapper_state) || {}).dig(name, :parameters) || implementation.parameters
      signed = (owner.instance_variable_get(:@trustmark_wrapper_state) || {}).dig(name, :signed)
      install_wrapper(owner, name, definition, parameters, signed)
      install_wrapper(singleton, name, definition, parameters, signed)
      singleton.send(:public, name)
      owner.send(:private, name)
    end

    def alias_method?(owner, name)
      method = owner.instance_method(name)
      method.original_name != name
    rescue NameError
      false
    end

    def method_parameters(owner, name, current, sig_proc, signed)
      unless signed
        implementation = owner_implementation(owner, name)
        return implementation.parameters
      end

      stored = (owner.instance_variable_get(:@trustmark_user_methods) || {})[name]
      return stored.parameters if stored && stored.parameters.none? { |kind, _| [:rest, :keyrest].include?(kind) }

      recovered = source_parameters(name, sig_proc || current)
      return recovered if recovered

      implementation = owner_implementation(owner, name)
      parameters = implementation.parameters
      return parameters if parameters.none? { |kind, _| [:rest, :keyrest].include?(kind) }

      nil
    end

    def source_parameters(name, source)
      return unless defined?(SorbetSource)

      SorbetSource.source_parameters(name, source)
    end

    def wrapper_header(names)
      unique = names.compact.uniq.length == names.length
      safe = unique && names.all? { |parameter| parameter && parameter.to_s.match?(PARAMETER_NAME) }
      locals = safe ? names.map(&:to_s) : names.each_index.map { |index| "tmarg#{index}" }
      used = locals.dup
      block = unused_local("__trustmark_block", used)
      used << block
      owner = unused_local("__trustmark_owner", used)
      [(locals + ["&#{block}"]).join(", "), locals, block, owner]
    end

    def unused_local(base, used)
      candidate = base
      suffix = 0
      while used.include?(candidate)
        suffix += 1
        candidate = "#{base}_#{suffix}"
      end
      candidate
    end

    def fail_closed(owner, name, error)
      message = error.message
      visibility = owner_visibility(owner, name)
      owner.instance_variable_set(:@trustmark_wrapping, true)
      SorbetAdapter.without_method_hooks do
        owner.send(:define_method, name) { |*| raise DeclarationError, message }
      end
      owner.send(visibility, name)
      contracts = owner.instance_variable_get(:@trustmark_contracts)
      contracts&.delete(name)
      SorbetAdapter.consume_pending_declaration
      raise error
    ensure
      owner.instance_variable_set(:@trustmark_wrapping, false)
      flush_rewrap(owner)
    end

    def reject_unpreservable_sig!(sig_proc)
      if defined?(SorbetSource)
        SorbetSource.reject_unpreservable_sig!(sig_proc)
        return
      end

      # Runtime-only mode has no Prism. A sig whose source is not a file cannot
      # be classified, so the signed contract is rejected at load, matching the
      # full gem.
      path, = sig_proc.source_location
      return if path && File.file?(path)

      raise DeclarationError, "Trustmark supports only a plain params/returns Sorbet sig"
    end

    def unpreservable_signature?(signature)
      mode = signature.respond_to?(:mode) ? signature.mode.to_s : "standard"
      return true unless mode == "standard"

      SorbetAdapter.void_return?(signature)
    end

    def reject_later_modifiers!(owner, name, sig_proc)
      return unless defined?(SorbetSource)

      SorbetSource.reject_later_modifiers!(owner, name, sig_proc)
    end


    def owner_visibility(owner, name)
      if PRIVATE_DEFINED.bind_call(owner, name, false)
        :private
      elsif PROTECTED_DEFINED.bind_call(owner, name, false)
        :protected
      else
        :public
      end
    end

    def invalidate_prepend(owner)
      owner.instance_variable_set(:@trustmark_user_prepended, nil)
    end

    def user_prepended?(owner)
      cached = owner.instance_variable_get(:@trustmark_user_prepended)
      return cached unless cached.nil?

      found = owner.ancestors.first != owner && !owner.ancestors.first.equal?(owner)
      found = owner.ancestors.take_while { |mod| !mod.equal?(owner) }.any?
      owner.instance_variable_set(:@trustmark_user_prepended, found)
      found
    end

    def reject_pending_signed_prepend!(owner, name)
      return unless user_prepended?(owner)
      return unless owner.instance_variable_get(:@trustmark_pending) || (owner.instance_variable_get(:@trustmark_contracts) || {})[name]
      return unless SorbetAdapter.sig_proc(owner, name)

      SorbetAdapter.consume_pending_declaration
      raise DeclarationError, "Trustmark does not support a Sorbet sig on #{name} when a module is prepended"
    end

    def reject_signed_prepend!(owner, name)
      return unless user_prepended?(owner)

      SorbetAdapter.consume_pending_declaration
      SorbetAdapter.clear_failed_sig(owner, name)
      SorbetAdapter.drop_sig_wrapper(owner, name)
      raise DeclarationError, "Trustmark does not support a Sorbet sig on #{name} when a module is prepended"
    end

    def wrap_module_function(owner, name)
      return unless PRIVATE_DEFINED.bind_call(owner, name, false)
      return unless PUBLIC_DEFINED.bind_call(owner.singleton_class, name)

      definition = (owner.instance_variable_get(:@trustmark_contracts) || {})[name]
      return unless definition

      apply_module_function(owner, name)
    end

    module_function(
      :attach, :wrapper_current?, :ensure_wrapped, :flush_rewrap, :remember_redefined_method, :restore_redefined_method, :preserve_signature_after_redefinition, :remember_signature, :sorbet_replacement?, :on_method_added, :remember_user_method,
      :on_singleton_method_added, :install, :install_wrapper, :invoke, :ensure_signature_supported, :run_contract, :build_validator,
      :callable_implementation, :owner_implementation, :preserved_visibility, :current_implementation,
      :apply_module_function, :alias_method?, :method_parameters, :wrapper_header, :unused_local,
      :fail_closed, :reject_unpreservable_sig!, :unpreservable_signature?,
      :reject_later_modifiers!, :source_parameters,
      :owner_visibility, :invalidate_prepend, :user_prepended?, :reject_pending_signed_prepend!, :reject_signed_prepend!, :wrap_module_function
    )
  end
end
