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
      wrapper_module(owner)
      install_visibility_hooks(owner)
    end

    def class_body_frame?
      frame = caller_locations(2, 8)&.find do |location|
        label = location.base_label.to_s
        label.include?("<class:") || label.include?("<module:") || %w[new class_eval module_eval class_exec module_exec].include?(label)
      end
      !frame.nil?
    end

    def watch_body_close(owner)
      existing = owner.instance_variable_get(:@trustmark_body_close_trace)
      existing&.disable
      trace = TracePoint.new(:end, :b_return) do |tp|
        next unless tp.self.equal?(owner)
        if tp.event == :b_return
          frames = caller_locations(1, 6) || []
          next unless frames.any? { |frame| %w[new class_eval module_eval class_exec module_exec].include?(frame.base_label) }
        end

        sync_contracted_visibility(owner)
        owner.instance_variable_set(:@trustmark_default_visibility, :public)
        owner.instance_variable_set(:@trustmark_module_function, false)
        trace.disable
        owner.instance_variable_set(:@trustmark_body_close_trace, nil)
      end
      owner.instance_variable_set(:@trustmark_body_close_trace, trace)
      trace.enable
    end

    def remove_wrapper(owner, name)
      mod = owner.instance_variable_get(:@trustmark_wrapper_module)
      return unless mod
      return unless mod.method_defined?(name) || mod.private_method_defined?(name) || mod.protected_method_defined?(name)

      owner.instance_variable_set(:@trustmark_wrapping, true)
      mod.send(:remove_method, name)
    ensure
      owner.instance_variable_set(:@trustmark_wrapping, false)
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
      return if owner.instance_variable_get(:@trustmark_wrapping)
      return if owner.instance_variable_get(:@trustmark_resolving_sig)
      return if owner.instance_variable_get(:@trustmark_aliasing)
      return if name.to_s.start_with?("__trustmark_")

      rebind_alias(owner, name)
      apply_default_visibility(owner, name)
      mirror_owner_visibility(owner, name)

      contracts = owner.instance_variable_get(:@trustmark_contracts) || {}
      owner.instance_variable_set(:@trustmark_contracts, contracts)
      return if alias_method?(owner, name)

      pending = owner.instance_variable_get(:@trustmark_pending)
      definition = pending || contracts[name]
      owner.instance_variable_set(:@trustmark_pending, nil) if pending
      if definition
      remember_user_method(owner, name)
        install(owner, name, definition)
        mirror_owner_visibility(owner, name)
      end
      wrap_module_function(owner, name)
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
      wrapper = owner.instance_variable_get(:@trustmark_wrapper_module)
      while method && !method.owner.equal?(owner)
        break if wrapper && method.owner.equal?(wrapper) && method.super_method.nil?

        method = method.super_method
      end
      return unless method && method.owner.equal?(owner)

      location = method.source_location&.first.to_s
      return if location.include?("/sorbet-runtime-") || location == SOURCE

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
      return if owner.instance_variable_get(:@trustmark_module_function)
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
      visible = owner.instance_method(name)
      wrapper = owner.instance_variable_get(:@trustmark_wrapper_module)
      if signed && wrapper && !visible.owner.equal?(wrapper)
        install_wrapper(owner, name, definition, parameters, signed)
        owner.instance_variable_get(:@trustmark_wrapper_state)[name][:signature] = state[:signature]
      end
    rescue DeclarationError => error
      fail_closed(owner, name, error)
    ensure
      owner.instance_variable_set(:@trustmark_installing, false)
    end

    def install_wrapper(owner, name, definition, parameters, signed)
      mod = wrapper_module(owner)
      visibility = owner_visibility(owner, name)
      names = parameters.filter_map { |kind, parameter| parameter unless kind == :block }
      header, locals, block_name, owner_name = wrapper_header(names)
      args = locals.empty? ? "[]" : "[#{locals.join(", ")}]"
      call_args = locals.join(", ")
      call = signed ? "Trustmark::Internal.invoke(self, #{owner_name}, #{name.inspect}, #{args}, #{block_name})" : "Trustmark::Internal.invoke_unsigned(self, #{owner_name}, #{name.inspect}, #{args})"
      source = "proc { |#{header}| #{call} { super(#{call_args}#{call_args.empty? ? "" : ", "}&#{block_name}) } }"
      file, line = implementation_location(owner, name)
      wrapper_binding = binding
      wrapper_binding.local_variable_set(owner_name.to_sym, owner)
      wrapper = eval(source, wrapper_binding, file, line)
      owner.instance_variable_set(:@trustmark_wrapping, true)
      SorbetAdapter.without_method_hooks { mod.send(:define_method, name, wrapper) }
      mod.send(visibility, name)
      contracts = owner.instance_variable_get(:@trustmark_contracts) || {}
      owner.instance_variable_set(:@trustmark_contracts, contracts)
      contracts[name] = definition
      state = owner.instance_variable_get(:@trustmark_wrapper_state) || {}
      previous_original = state[name]&.[](:original_method)
      original = (owner.instance_variable_get(:@trustmark_user_methods) || {})[name] || previous_original
      state[name] = { definition: definition, signed: signed, validator: nil, parameters: parameters, mutex: Mutex.new, original_method: original, signature: state[name]&.[](:signature) }
      owner.instance_variable_set(:@trustmark_wrapper_state, state)
    ensure
      owner.instance_variable_set(:@trustmark_wrapping, false)
    end

    def invoke_unsigned(receiver, owner, name, args)
      definition = owner.instance_variable_get(:@trustmark_wrapper_state).fetch(name)[:definition]
      definition.check_before(receiver, name, args)
      result = yield
      definition.check_after(receiver, name, args, result)
      result
    end

    def invoke(receiver, owner, name, args, block)
      state = owner.instance_variable_get(:@trustmark_wrapper_state).fetch(name)
      if state[:signed]
        if Thread.current[:trustmark_resolving_signature]
          return yield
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

        implementation = owner_implementation(owner, name)
        return run_contract(receiver, owner, name, args, block) { implementation.bind_call(receiver, *args, &block) }
      end

      run_contract(receiver, owner, name, args, block) { yield }
    end

    def ensure_signature_supported(owner, name, state)
      return if state[:signature_checked]

      state[:mutex].synchronize do
        return if state[:signature_checked]

        owner.instance_variable_set(:@trustmark_resolving_sig, true)
        Thread.current[:trustmark_resolving_signature] = true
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
          Thread.current[:trustmark_resolving_signature] = false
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
        Thread.current[:trustmark_resolving_signature] = true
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
          Thread.current[:trustmark_resolving_signature] = false
          owner.instance_variable_set(:@trustmark_resolving_sig, false)
          state[:resolving_thread] = nil
          state[:validator] = nil if state[:validator] == :resolving
        end
      end
    end

    def wrapper_module(owner)
      existing = owner.instance_variable_get(:@trustmark_wrapper_module)
      return existing if existing

      mod = Module.new
      label = owner.name || owner.inspect
      mod.define_singleton_method(:inspect) { "Trustmark::Contracts(#{label})" }
      mod.define_singleton_method(:to_s) { "Trustmark::Contracts(#{label})" }
      mod.instance_variable_set(:@trustmark_owner, owner)
      owner.instance_variable_set(:@trustmark_wrapper_module, mod)
      owner.prepend(mod)
      mod
    end

    def wrapper_owner(owner_id)
      owner_id
    end

    def alias_owner_method(owner, new_name, old_name)
      implementation = owner_implementation(owner, old_name)
      sorbet = implementation.source_location&.first.to_s.include?("sorbet-runtime")
      signed = (owner.instance_variable_get(:@trustmark_wrapper_state) || {}).dig(old_name.to_sym, :signed)
      method = if signed || sorbet
        implementation
      else
        (owner.instance_variable_get(:@trustmark_user_methods) || {})[old_name.to_sym] || implementation
      end
      visibility = inherited_visibility(owner, old_name)
      owner.instance_variable_set(:@trustmark_aliasing, true)
      owner.send(:define_method, new_name, method)
      owner.send(visibility, new_name)
      new_name.to_sym
    ensure
      owner.instance_variable_set(:@trustmark_aliasing, false)
    end

    def remirror_visibility_call(owner, called, _names)
      return unless %i[private protected public module_function private_class_method].include?(called.to_sym)

      sync_contracted_visibility(owner)
    end

    def remirror_named_singleton(owner, names)
      return if names.empty?

      sync_contracted_visibility(owner)
      names.each { |name| mirror_singleton_visibility(owner, :private, [name.to_sym]) }
    end

    def user_method(owner, name)
      method = owner_implementation(owner, name)
      4.times do
        location = method.source_location&.first.to_s
        break if File.file?(location) && !location.include?("/sorbet-runtime-") && location != SOURCE

        nxt = method.super_method
        break unless nxt

        method = nxt
      end
      method
    end

    def callable_implementation(owner, name)
      stored = (owner.instance_variable_get(:@trustmark_user_methods) || {})[name]
      current = owner_implementation(owner, name)
      return stored if stored && current.parameters.any? { |kind, _| [:rest, :keyrest].include?(kind) }

      current
    end

    def owner_implementation(owner, name)
      method = owner.instance_method(name)
      wrappers = owner.instance_variable_get(:@trustmark_wrapper_module)
      while method && wrappers && method.owner.equal?(wrappers)
        method = method.super_method
      end
      method || owner.instance_method(name)
    end

    def change_visibility(owner, visibility, names)
      return owner if names.empty?

      mirror_visibility(owner, visibility, names)
      owner
    end

    def change_module_function(owner, names)
      return owner if names.empty?

      names.each { |name| apply_module_function(owner, name.to_sym) }
      owner
    end

    def apply_send_visibility(owner, name)
      visibility = owner.instance_variable_get(:@trustmark_send_visibility)
      return unless visibility

      owner.instance_variable_set(:@trustmark_send_visibility, nil)
      owner.send(visibility, name) unless visibility == :public
    end

    def remember_default_visibility(owner, visibility)
      owner.instance_variable_set(:@trustmark_default_visibility, visibility)
    end

    def apply_default_visibility(owner, name)
      unless class_body_frame?
        owner.instance_variable_set(:@trustmark_default_visibility, nil)
        owner.instance_variable_set(:@trustmark_module_function, false)
        return
      end

      return if owner.private_method_defined?(name, false) || owner.protected_method_defined?(name, false)

      if owner.instance_variable_get(:@trustmark_module_function)
        owner.send(:private, name)
        singleton = owner.singleton_class
        singleton.send(:define_method, name, owner.instance_method(name))
        singleton.send(:public, name)
        return
      end

      visibility = owner.instance_variable_get(:@trustmark_default_visibility) || :public
      owner.send(visibility, name) unless visibility == :public
    end

    def mirror_owner_visibility(owner, name)
      visibility = if PRIVATE_DEFINED.bind_call(owner, name)
        :private
      elsif PROTECTED_DEFINED.bind_call(owner, name)
        :protected
      else
        :public
      end
      mirror_visibility(owner, visibility, [name])
    end

    def mirror_singleton_visibility(owner, visibility, names)
      singleton = owner.singleton_class
      names.each { |name| mirror_visibility(singleton, visibility, [name]) }
    end

    def apply_module_function(owner, name)
      return unless owner.method_defined?(name) || owner.private_method_defined?(name)

      implementation = owner_implementation(owner, name)
      singleton = owner.singleton_class
      owner.instance_variable_set(:@trustmark_wrapping, true)
      singleton.send(:define_method, name, implementation)
      singleton.send(:public, name)
      owner.send(:private, name)
      owner.instance_variable_set(:@trustmark_wrapping, false)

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
      mirror_visibility(owner, :private, [name])
    end

    def alias_method?(owner, name)
      method = owner.instance_method(name)
      method.original_name != name
    rescue NameError
      false
    end

    def rebind_alias(owner, name)
      return unless alias_method?(owner, name)

      original = owner.instance_method(name).original_name
      return unless owner.method_defined?(original) || owner.private_method_defined?(original) || owner.protected_method_defined?(original)

      alias_owner_method(owner, name, original)
    end

    def mirror_visibility(owner, visibility, names)
      mod = owner.instance_variable_get(:@trustmark_wrapper_module)
      return if names.empty? || mod.nil?

      names.each do |name|
        name = name.to_sym
        mod.send(visibility, name) if wrapper_defined?(mod, name)
      end
    end

    def wrapper_defined?(mod, name)
      mod.public_method_defined?(name) || mod.private_method_defined?(name) || mod.protected_method_defined?(name)
    end

    def visibility_of(owner, name)
      inherited_visibility(owner, name)
    end

    def inherited_visibility(owner, name)
      implementation = owner_implementation(owner, name)
      holder = implementation.owner
      if holder.private_method_defined?(implementation.original_name) || holder.private_method_defined?(name)
        :private
      elsif holder.protected_method_defined?(implementation.original_name) || holder.protected_method_defined?(name)
        :protected
      else
        :public
      end
    end

    def owner_private?(owner, name)
      implementation = owner_implementation(owner, name)
      holder = implementation.owner
      holder.equal?(owner.instance_variable_get(:@trustmark_wrapper_module)) ? false : holder.private_method_defined?(name) || holder.private_method_defined?(implementation.original_name)
    rescue NameError
      false
    end

    def owner_protected?(owner, name)
      implementation = owner_implementation(owner, name)
      holder = implementation.owner
      holder.protected_method_defined?(name) || holder.protected_method_defined?(implementation.original_name)
    rescue NameError
      false
    end

    def wrapper_public?(owner, name)
      mod = owner.instance_variable_get(:@trustmark_wrapper_module)
      mod && mod.public_method_defined?(name)
    end

    def implementation_location(owner, name)
      location = owner_implementation(owner, name).source_location
      return [SOURCE, 1] unless location && location.first && File.file?(location.first)

      location
    rescue NameError
      [SOURCE, 1]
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
      owner.instance_variable_set(:@trustmark_wrapping, true)
      SorbetAdapter.without_method_hooks do
        owner.send(:define_method, name) { |*| raise DeclarationError, message }
      end
      contracts = owner.instance_variable_get(:@trustmark_contracts)
      contracts&.delete(name)
      SorbetAdapter.consume_pending_declaration
      raise error
    ensure
      owner.instance_variable_set(:@trustmark_wrapping, false)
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


    def sync_visibility_query(owner)
      sync_contracted_visibility(owner)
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

      wrapper = owner.instance_variable_get(:@trustmark_wrapper_module)
      found = owner.ancestors.take_while { |mod| !mod.equal?(owner) }.any? { |mod| !mod.equal?(wrapper) }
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

    def sync_contracted_visibility(owner)
      return if Thread.current[:trustmark_syncing_visibility]

      Thread.current[:trustmark_syncing_visibility] = true
      begin
        sync_contracted_visibility_now(owner)
      ensure
        Thread.current[:trustmark_syncing_visibility] = false
      end
    end

    def sync_contracted_visibility_now(owner)
      contracts = owner.instance_variable_get(:@trustmark_contracts) || {}
      contracts.each_key do |name|
        mirror_visibility(owner, owner_visibility(owner, name), [name])
        wrap_module_function(owner, name)
      end
      singleton_contracts = owner.singleton_class.instance_variable_get(:@trustmark_contracts) || {}
      singleton_contracts.each_key do |name|
        wrap_module_function(owner, name)
        mirror_visibility(owner.singleton_class, :public, [name]) if PUBLIC_DEFINED.bind_call(owner.singleton_class, name)
      end
    end

    def install_visibility_hooks(owner)
      return if owner.instance_variable_get(:@trustmark_visibility_hooks)

      owner.instance_variable_set(:@trustmark_visibility_hooks, true)
      hooks = Module.new do
        def private(*names)
          result = super
          if names.empty?
            Trustmark::Internal.remember_default_visibility(self, :private)
          else
            Trustmark::Internal.remirror_named(self, names)
          end
          result
        end

        def protected(*names)
          result = super
          if names.empty?
            Trustmark::Internal.remember_default_visibility(self, :protected)
          else
            Trustmark::Internal.remirror_named(self, names)
          end
          result
        end

        def public(*names)
          result = super
          if names.empty?
            Trustmark::Internal.remember_default_visibility(self, :public)
          else
            Trustmark::Internal.remirror_named(self, names)
          end
          result
        end

        def module_function(*names)
          result = super
          if names.empty?
            Trustmark::Internal.remember_default_visibility(self, :private)
            instance_variable_set(:@trustmark_module_function, true)
          else
            names.each { |name| Trustmark::Internal.wrap_module_function(self, name.to_sym) }
          end
          result
        end

        private :private, :protected, :public, :module_function
      end
      owner.singleton_class.prepend(hooks)
      owner.instance_variable_set(:@trustmark_visibility_hook_module, hooks)
    end

    def uninstall_visibility_hooks(owner)
      hooks = owner.instance_variable_get(:@trustmark_visibility_hook_module)
      return unless hooks

      %i[private protected public module_function].each do |name|
        hooks.send(:remove_method, name) if hooks.private_method_defined?(name) || hooks.method_defined?(name)
      end
      owner.instance_variable_set(:@trustmark_visibility_hooks, false)
    end

    def remirror_named(owner, names)
      return if names.empty?

      names.each do |name|
        name = name.to_sym
        next unless (owner.instance_variable_get(:@trustmark_contracts) || {})[name]

        mirror_visibility(owner, owner_visibility(owner, name), [name])
      end
    end

    module_function(
      :attach, :class_body_frame?, :remember_default_visibility, :remember_redefined_method, :restore_redefined_method, :preserve_signature_after_redefinition, :remember_signature, :watch_body_close, :invoke_unsigned, :remove_wrapper, :sorbet_replacement?, :on_method_added, :remember_user_method,
      :on_singleton_method_added, :install, :install_wrapper, :invoke, :ensure_signature_supported, :run_contract, :build_validator,
      :wrapper_module, :wrapper_owner, :alias_owner_method, :user_method, :callable_implementation, :owner_implementation,
      :change_visibility, :change_module_function, :apply_send_visibility, :apply_default_visibility, :mirror_owner_visibility, :mirror_singleton_visibility,
      :remirror_visibility_call, :remirror_named_singleton,
      :apply_default_visibility, :apply_module_function, :alias_method?, :rebind_alias, :mirror_visibility,
      :wrapper_defined?, :visibility_of, :inherited_visibility, :owner_private?, :owner_protected?,
      :wrapper_public?, :implementation_location, :method_parameters, :wrapper_header, :unused_local,
      :fail_closed, :reject_unpreservable_sig!, :unpreservable_signature?,
      :reject_later_modifiers!, :source_parameters,
      :sync_visibility_query, :sync_contracted_visibility_now, :owner_visibility, :invalidate_prepend, :user_prepended?, :reject_pending_signed_prepend!, :reject_signed_prepend!, :wrap_module_function,
      :sync_contracted_visibility, :install_visibility_hooks, :uninstall_visibility_hooks,
      :remirror_named
    )
  end
end
