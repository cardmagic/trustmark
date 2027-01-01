# frozen_string_literal: true

module Trustmark
  # Implementation helpers. User classes never receive these methods.
  module Internal
    PRIVATE_DEFINED = Module.instance_method(:private_method_defined?)
    PROTECTED_DEFINED = Module.instance_method(:protected_method_defined?)
    PUBLIC_DEFINED = Module.instance_method(:public_method_defined?)
    MODULE_LT = Module.instance_method(:<)
    MODULE_ANCESTORS = Module.instance_method(:ancestors)
    EMPTY_ANCESTORS = [].freeze
    CVAR_STAT_AVAILABLE = defined?(RubyVM) && RubyVM.respond_to?(:stat) && RubyVM.stat.key?(:global_cvar_state)
    SOURCE = Trustmark.const_get(:SOURCE)
    PARAMETER_NAME = Trustmark.const_get(:SAFE_PARAMETER_NAME)
    @invariant_generation = 0

    def attach(owner)
      owner.instance_variable_set(:@trustmark_contracts, owner.instance_variable_get(:@trustmark_contracts) || {})
    end

    def wrapper_current?(owner, name)
      state = (owner.instance_variable_get(:@trustmark_wrapper_state) || {})[name]
      wrapper = state && state[:wrapper]
      return false unless wrapper

      owned_method(owner, name) == wrapper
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
        pending = owner.instance_variable_get(:@trustmark_pending)
        definition = pending || contracts[name]
        owner.instance_variable_set(:@trustmark_pending, nil) if pending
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

    def owned_method(owner, name)
      method = owner.instance_method(name)
      while method && !method.owner.equal?(owner)
        method = method.super_method
      end
      method if method&.owner&.equal?(owner)
    rescue NameError
      nil
    end

    def remember_redefined_method(owner, name)
      method = owned_method(owner, name)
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
      return unless method&.owner&.equal?(owner)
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
        begin
          Module.instance_method(:define_method).bind_call(owner, name, current)
        ensure
          owner.instance_variable_set(:@trustmark_wrapping, false)
          flush_rewrap(owner)
        end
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
      method = owned_method(owner, name)
      return unless method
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

    def prepare_class_methods(base)
      return unless base.is_a?(Module)

      if base.singleton_class?
        attached = base.attached_object
        return if attached.instance_variable_get(:@trustmark_singleton_hook)
        return if attached.instance_variable_defined?(:@trustmark_contracts)

        attached.instance_variable_set(:@trustmark_singleton_hook, true)
        hook = Module.new do
          def singleton_method_added(name)
            super
            Trustmark::Internal.on_singleton_method_added(self, name)
          end
        end
        attached.singleton_class.prepend(hook)
      else
        singleton = base.singleton_class
        extension = base.instance_variable_get(:@trustmark_extension) || Trustmark
        Trustmark.apply_mode(singleton, true, extension: extension)
      end
    end

    def on_singleton_method_added(owner, name)
      singleton = owner.singleton_class
      if owner.instance_variable_get(:@trustmark_wrapping) || singleton.instance_variable_get(:@trustmark_wrapping)
        pending = singleton.instance_variable_get(:@trustmark_rewrap) || {}
        pending[name] = true
        singleton.instance_variable_set(:@trustmark_rewrap, pending)
        return
      end

      unless ::Module === owner
        pending = owner.instance_variable_get(:@trustmark_pending) || singleton.instance_variable_get(:@trustmark_pending)
        contracts = owner.instance_variable_get(:@trustmark_contracts) || {}
        singleton_contracts = singleton.instance_variable_get(:@trustmark_contracts) || {}
        return unless pending || contracts[name] || singleton_contracts[name]

        raise DeclarationError, unsupported_individual_object_message(owner)
      end

      if module_function_entry?(owner, name)
        wrap_module_function(owner, name)
        return
      end

      singleton = owner.singleton_class
      pending = singleton.instance_variable_get(:@trustmark_pending) || owner.instance_variable_get(:@trustmark_pending)
      definition = pending || (singleton.instance_variable_get(:@trustmark_contracts) || {})[name]
      return unless definition

      begin
        if pending && !MethodShape.declared_singleton_method?(singleton.instance_method(name), owner)
          raise DeclarationError, "Trustmark does not support singleton methods"
        end

        if singleton.instance_variable_get(:@trustmark_pending)
          singleton.instance_variable_set(:@trustmark_pending, nil)
        elsif owner.instance_variable_get(:@trustmark_pending)
          owner.instance_variable_set(:@trustmark_pending, nil)
        end
      end
      attach(singleton)
      remember_user_method(singleton, name)
      install(singleton, name, definition)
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
      visible = parameters.reject { |kind, _| kind == :block }
      definition.validate!(visible)
      if shaped_parameters?(visible)
        defaults, frozen_strings = parameter_defaults(owner, name, visible)
      else
        defaults, frozen_strings = nil, nil
      end
      install_wrapper(owner, name, definition, parameters, signed, defaults, frozen_strings)
      state = owner.instance_variable_get(:@trustmark_wrapper_state)[name]
      state[:signature] = sig_proc ? nil : signature
    rescue DeclarationError => error
      fail_closed(owner, name, error)
    ensure
      owner.instance_variable_set(:@trustmark_installing, false)
    end

    def install_wrapper(owner, name, definition, parameters, signed, defaults = nil, frozen_strings = nil)
      unless shaped_parameters?(parameters)
        return install_required_positional_wrapper(owner, name, definition, parameters, signed)
      end

      previous = (owner.instance_variable_get(:@trustmark_wrapper_state) || {})[name]
      if defaults.nil?
        if previous && previous[:defaults]
          defaults = previous[:defaults]
          frozen_strings = previous[:frozen_strings] if frozen_strings.nil?
        else
          defaults, frozen_strings = parameter_defaults(owner, name, parameters.reject { |kind, _| kind == :block })
        end
      end
      visibility = preserved_visibility(owner, name, previous)
      names = parameters.filter_map { |kind, parameter| parameter unless kind == :block }
      missing_name = unused_local("__trustmark_missing", names.each_with_index.map { |parameter, index| wrapper_local(parameter, index) })
      header, locals, block_name, owner_name = shaped_header(parameters, missing_name)
      args = locals.empty? ? "[]" : "[#{locals.join(", ")}]"
      owner.instance_variable_set(:@trustmark_wrapping, true)
      implementation = current_implementation(owner, name, previous)
      state = owner.instance_variable_get(:@trustmark_wrapper_state) || {}
      previous_original = previous&.[](:original_method)
      original = (owner.instance_variable_get(:@trustmark_user_methods) || {})[name] || previous_original
      state[name] = { definition: definition, signed: signed, validator: nil, parameters: parameters, mutex: Mutex.new, original_method: original, signature: previous&.[](:signature), implementation: implementation, visibility: visibility, defaults: defaults, frozen_strings: frozen_strings }
      owner.instance_variable_set(:@trustmark_wrapper_state, state)
      used = locals + [block_name, owner_name, missing_name]
      definition_name = unused_local("__trustmark_definition", used)
      used << definition_name
      captured_name = unused_local("__trustmark_captured", used)
      used << captured_name
      parameters_name = unused_local("__trustmark_parameters", used)
      used << parameters_name
      defaults_name = unused_local("__trustmark_defaults", used)
      used << defaults_name
      frozen_name = unused_local("__trustmark_frozen", used)
      used << frozen_name
      result_name = unused_local("__trustmark_result", used)
      forwarded = forwarded_arguments(parameters, locals)
      fill = default_fill(parameters, locals, missing_name, defaults_name, frozen_name)
      stateful = stateful_wrapper_needed?(owner, definition)
      call = if signed
        "#{fill}Trustmark::Internal.invoke(self, #{owner_name}, #{name.inspect}, #{args}, #{block_name}, #{captured_name}, #{definition_name})"
      elsif stateful
        "#{fill}Trustmark::Internal.run_stateful_contract(self, #{owner_name}, #{name.inspect}, #{args}, #{definition_name}, #{parameters_name}) { #{captured_name}.bind_call(self, #{forwarded}, &#{block_name}) }"
      else
        "#{fill}#{definition_name}.check_before_shaped(self, #{name.inspect}, #{args}, #{parameters_name}); #{result_name} = #{captured_name}.bind_call(self, #{forwarded}, &#{block_name}); #{definition_name}.check_after_shaped(self, #{name.inspect}, #{args}, #{result_name}, #{parameters_name}); #{result_name}"
      end
      values = {
        owner_name => owner, definition_name => definition, captured_name => implementation,
        parameters_name => parameters, missing_name => MethodShape::MISSING,
        defaults_name => defaults, frozen_name => frozen_strings
      }
      reserved_kind = if signed
        :signed
      elsif stateful
        :stateful
      else
        :shaped
      end
      wrapper = if reserved_shape?(parameters)
        build_reserved_wrapper(name, parameters, reserved_kind, {
          owner: owner, definition: definition, captured: implementation, parameters: parameters,
          defaults: defaults, frozen: frozen_strings
        }, frozen_strings)
      else
        build_wrapper_proc(header, call, values, frozen_strings)
      end
      SorbetAdapter.without_method_hooks { owner.send(:define_method, name, wrapper) }
      owner.send(visibility, name)
      contracts = owner.instance_variable_get(:@trustmark_contracts) || {}
      owner.instance_variable_set(:@trustmark_contracts, contracts)
      contracts[name] = definition
      state[name][:wrapper] = owned_method(owner, name) || owner.instance_method(name)
      state[name][:wrapper_path] = stateful ? :stateful : :shaped
    ensure
      owner.instance_variable_set(:@trustmark_wrapping, false)
      flush_rewrap(owner)
    end

    def install_required_positional_wrapper(owner, name, definition, parameters, signed)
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
      stateful = stateful_wrapper_needed?(owner, definition)
      state[name] = { definition: definition, signed: signed, validator: nil, parameters: parameters, mutex: Mutex.new, original_method: original, signature: previous&.[](:signature), implementation: implementation, visibility: visibility, wrapper_path: stateful ? :stateful : :required_positional }
      owner.instance_variable_set(:@trustmark_wrapper_state, state)
      used = locals + [block_name, owner_name]
      definition_name = unused_local("__trustmark_definition", used)
      used << definition_name
      captured_name = unused_local("__trustmark_captured", used)
      used << captured_name
      result_name = unused_local("__trustmark_result", used)
      call = if signed
        "Trustmark::Internal.invoke(self, #{owner_name}, #{name.inspect}, #{args}, #{block_name}, #{captured_name}, #{definition_name})"
      elsif stateful
        "Trustmark::Internal.run_stateful_contract(self, #{owner_name}, #{name.inspect}, #{args}, #{definition_name}) { #{captured_name}.bind_call(self, *#{args}, &#{block_name}) }"
      else
        "#{definition_name}.check_before(self, #{name.inspect}, #{args}); #{result_name} = #{captured_name}.bind_call(self, *#{args}, &#{block_name}); #{definition_name}.check_after(self, #{name.inspect}, #{args}, #{result_name}); #{result_name}"
      end
      wrapper = build_wrapper_proc(header, call, { owner_name => owner, definition_name => definition, captured_name => implementation })
      SorbetAdapter.without_method_hooks { owner.send(:define_method, name, wrapper) }
      owner.send(visibility, name)
      contracts = owner.instance_variable_get(:@trustmark_contracts) || {}
      owner.instance_variable_set(:@trustmark_contracts, contracts)
      contracts[name] = definition
      state[name][:wrapper] = owned_method(owner, name) || owner.instance_method(name)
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

      owned_method(owner, name) || previous&.[](:implementation)
    end

    def invoke(receiver, owner, name, args, block, captured, definition = nil)
      state = owner.instance_variable_get(:@trustmark_wrapper_state)[name]
      if definition && state && !state[:implementation].equal?(captured)
        return invoke_stale(receiver, owner, name, args, block, captured, definition)
      end
      state ||= owner.instance_variable_get(:@trustmark_wrapper_state).fetch(name)

      if state[:signed]
        resolving = Thread.current[:trustmark_resolving_signature]
        if resolving && resolving[0].equal?(owner) && resolving[1] == name
          return bind_captured(captured, receiver, args, block, state[:parameters])
        end
        reject_signed_prepend!(owner, name)
        preserve_signature_after_redefinition(owner, name, state)
        validator = state[:validator]
        validator = build_validator(owner, name, state) unless validator.is_a?(UnboundMethod)
        if validator.is_a?(UnboundMethod) && validator.owner.is_a?(Module) && !validator.owner.equal?(owner)
          begin
            return bind_captured(validator, receiver, args, block, state[:parameters])
          ensure
            SorbetAdapter.consume_sig_wrapper(owner, name) if state[:signature]
          end
        end

        return run_contract(receiver, owner, name, args, block) { bind_captured(captured, receiver, args, block, state[:parameters]) }
      end

      run_contract(receiver, owner, name, args, block) { bind_captured(captured, receiver, args, block, state[:parameters]) }
    end

    def run_contract(receiver, owner, name, args, block, &body)
      entry = owner.instance_variable_get(:@trustmark_wrapper_state).fetch(name)
      definition = entry[:definition]
      parameters = entry[:parameters]
      shaped = shaped_parameters?(parameters)
      shaped_params = shaped ? parameters : nil
      if stateful_wrapper_needed?(owner, definition)
        return run_stateful_contract(receiver, owner, name, args, definition, shaped_params, &body)
      end

      if shaped
        definition.check_before_shaped(receiver, name, args, parameters)
      else
        definition.check_before(receiver, name, args)
      end
      result = yield
      if shaped
        definition.check_after_shaped(receiver, name, args, result, parameters)
      else
        definition.check_after(receiver, name, args, result)
      end
      result
    end

    def invoke_stale(receiver, owner, name, args, block, captured, definition)
      if stateful_wrapper_needed?(owner, definition)
        return run_stateful_contract(receiver, owner, name, args, definition) { captured.bind_call(receiver, *args, &block) }
      end

      definition.check_before(receiver, name, args)
      result = captured.bind_call(receiver, *args, &block)
      definition.check_after(receiver, name, args, result)
      result
    end

    def register_invariant_owner(owner)
      @invariant_generation += 1
      rewrap_for_invariants(owner)
    end

    def own_invariants?(owner)
      invariants = owner.instance_variable_get(:@trustmark_invariants)
      !invariants.nil? && !invariants.empty?
    end

    def ancestor_invariant_owners(owner)
      gen = @invariant_generation
      return EMPTY_ANCESTORS if gen.zero?

      cvar = CVAR_STAT_AVAILABLE ? RubyVM.stat(:global_cvar_state) : 0
      return owner.instance_variable_get(:@trustmark_ancestor_invariants) if cached_invariants_valid?(owner, gen, cvar)

      found = MODULE_ANCESTORS.bind_call(owner).select { |ancestor| own_invariants?(ancestor) }.freeze
      cache_ancestor_invariants(owner, found, gen, cvar)
      found
    end

    def cached_invariants_valid?(owner, gen, cvar)
      owner.instance_variable_get(:@trustmark_invariant_gen) == gen &&
        owner.instance_variable_get(:@trustmark_cvar_state) == cvar
    end

    def cache_ancestor_invariants(owner, found, gen, cvar)
      return if owner.frozen?

      owner.instance_variable_set(:@trustmark_ancestor_invariants, found)
      owner.instance_variable_set(:@trustmark_invariant_gen, gen)
      owner.instance_variable_set(:@trustmark_cvar_state, cvar)
    end

    def owner_has_invariants?(owner)
      !ancestor_invariant_owners(owner).empty?
    end

    def stateful_wrapper_needed?(owner, definition)
      definition.stateful? || owner_has_invariants?(owner)
    end

    def check_invariants(receiver, owner, name)
      invariants = owner.instance_variable_get(:@trustmark_invariants)
      return if invariants.nil? || invariants.empty?

      invariants.each { |invariant| invariant.check!(receiver, name) }
    end

    def on_module_hook(args, mod)
      return unless args.length == 1 && Module === args.first

      on_ancestors_changed(args.first, [mod])
    end

    def on_extended_hook(args, mod)
      return unless args.length == 1 && Module === args.first

      on_ancestors_changed(args.first.singleton_class, [mod])
    end

    def on_ancestors_changed(owner, modules)
      return if @invariant_generation.zero?
      return unless modules.any? { |mod| Module === mod && owner_has_invariants?(mod) }

      @invariant_generation += 1
      rewrap_for_invariants(owner)
    end

    def rewrap_for_invariants(owner)
      rewrap_owner_contracts(owner)
      ObjectSpace.each_object(Module) do |descendant|
        next if descendant.equal?(owner)
        next unless descendant.instance_variable_defined?(:@trustmark_contracts)
        next unless MODULE_LT.bind_call(descendant, owner)

        rewrap_owner_contracts(descendant)
      end
    end

    def rewrap_owner_contracts(owner)
      return if owner.frozen?

      contracts = owner.instance_variable_get(:@trustmark_contracts)
      return if contracts.nil? || contracts.empty?

      state = owner.instance_variable_get(:@trustmark_wrapper_state) || {}
      contracts.each do |name, definition|
        entry = state[name]
        next unless entry
        next if entry[:wrapper_path] == :stateful || entry[:signed]
        next unless wrapper_current?(owner, name)

        install_wrapper(owner, name, definition, entry[:parameters], entry[:signed], entry[:defaults], entry[:frozen_strings])
      end
    end

    def run_stateful_contract(receiver, owner, name, args, definition, parameters = nil)
      active = (Thread.current[:__trustmark_active] ||= {}.compare_by_identity)
      entry = active[receiver]
      outermost = entry.nil?
      entry = (active[receiver] = [0, []]) if outermost
      entry[0] += 1
      ready = false
      before = nil
      begin
        if definition.guard_passes?(receiver, args, parameters)
          run_before_hooks(receiver, name, args, definition, parameters)
          before = definition.capture_snapshot(receiver, args, parameters)
          ready = true
        end
      ensure
        decrement_active(active, receiver, entry) unless ready
      end
      return yield unless ready

      begin
        result = yield
        definition.check_after_stateful(receiver, name, args, result, before, parameters)
        record_invariant_owner(entry[1], owner, name)
        check_recorded_invariants(receiver, entry[1]) if outermost
        result
      ensure
        decrement_active(active, receiver, entry)
      end
    end

    def run_before_hooks(receiver, name, args, definition, parameters)
      return definition.check_before_shaped(receiver, name, args, parameters) if parameters

      definition.check_before(receiver, name, args)
    end

    def record_invariant_owner(recorded, owner, name)
      ancestor_invariant_owners(owner).each do |ancestor|
        existing = recorded.find { |entry_owner, _| entry_owner.equal?(ancestor) }
        next existing[1] = name if existing

        recorded << [ancestor, name]
      end
    end

    def check_recorded_invariants(receiver, recorded)
      recorded.dup.each { |entry_owner, method_name| check_invariants(receiver, entry_owner, method_name) }
    end

    def decrement_active(active, receiver, entry)
      entry[0] -= 1
      active.delete(receiver) if entry[0].zero?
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
          signature ||= module_function_signature(owner, name)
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
          parameters = state[:parameters]
          shaped = shaped_parameters?(parameters)
          names = parameters.filter_map { |kind, parameter| parameter unless kind == :block }
          if shaped
            missing_name = unused_local("__trustmark_missing", names.each_with_index.map { |parameter, index| wrapper_local(parameter, index) })
            header, locals, block_name, owner_name = shaped_header(parameters, missing_name)
          else
            locals = names.each_index.map { |index| "tmarg#{index}" }
            header, _generated, block_name, owner_name = wrapper_header(locals.map(&:to_sym))
            missing_name = nil
          end
          list = locals.empty? ? "[]" : "[#{locals.join(", ")}]"
          defaults_name = unused_local("__trustmark_defaults", locals + [block_name, owner_name, missing_name].compact)
          frozen_name = unused_local("__trustmark_frozen", locals + [block_name, owner_name, missing_name, defaults_name].compact)
          current_name = unused_local("__trustmark_current", locals + [block_name, owner_name, missing_name, defaults_name, frozen_name].compact)
          forwarded = shaped ? forwarded_arguments(parameters, locals) : "*#{list}"
          fill = shaped ? default_fill(parameters, locals, missing_name, defaults_name, frozen_name) : ""
          call = "#{fill}#{current_name} = Trustmark::Internal.callable_implementation(#{owner_name}, #{name.inspect}); Trustmark::Internal.run_contract(self, #{owner_name}, #{name.inspect}, #{list}, #{block_name}) { #{current_name}.bind_call(self, #{forwarded}, &#{block_name}) }"
          values = { owner_name => owner }
          if shaped
            values[missing_name] = MethodShape::MISSING
            values[defaults_name] = state[:defaults] || {}
            values[frozen_name] = state[:frozen_strings]
          end
          wrapper = if reserved_shape?(parameters)
            build_reserved_wrapper(name, parameters, :validator, {
              owner: owner, defaults: state[:defaults] || {}, frozen: state[:frozen_strings], parameters: parameters
            }, state[:frozen_strings])
          else
            build_wrapper_proc(header, call, values, state[:frozen_strings])
          end
          hidden.define_method(name, wrapper)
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

      owned_method(owner, name) || stored
    end

    def apply_module_function(owner, name)
      return unless owner.method_defined?(name) || owner.private_method_defined?(name)

      implementation = owner_implementation(owner, name)
      singleton = owner.singleton_class
      owner.instance_variable_set(:@trustmark_wrapping, true)
      begin
        SorbetAdapter.without_method_hooks { singleton.send(:define_method, name, implementation) }
        singleton.send(:public, name)
        owner.send(:private, name)
      ensure
        owner.instance_variable_set(:@trustmark_wrapping, false)
        flush_rewrap(owner)
      end

      definition = (owner.instance_variable_get(:@trustmark_contracts) || {})[name]
      unless definition
        singleton.send(:public, name)
        return
      end

      state = (owner.instance_variable_get(:@trustmark_wrapper_state) || {})[name] || {}
      parameters = state[:parameters] || implementation.parameters
      signed = state[:signed]
      install_wrapper(owner, name, definition, parameters, signed)
      state = (owner.instance_variable_get(:@trustmark_wrapper_state) || {})[name] || {}
      install_wrapper(singleton, name, definition, parameters, signed, state[:defaults], state[:frozen_strings])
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
        return normalize_parameters(implementation.parameters)
      end

      stored = (owner.instance_variable_get(:@trustmark_user_methods) || {})[name]
      if stored && stored.parameters.none? { |kind, _| [:rest, :keyrest].include?(kind) }
        return normalize_parameters(stored.parameters)
      end

      recovered = source_parameters(name, sig_proc || current)
      return normalize_parameters(recovered) if recovered

      implementation = owner_implementation(owner, name)
      parameters = implementation.parameters
      return normalize_parameters(parameters) if parameters.none? { |kind, _| [:rest, :keyrest].include?(kind) }

      nil
    end

    # Ruby reports a destructured required parameter as `[:req]` with no name.
    # Give it a shape the DSL validation rejects explicitly instead of letting
    # wrapper generation or source recovery raise NoMethodError.
    def normalize_parameters(parameters)
      parameters.map do |kind, parameter|
        kind == :req && parameter.nil? ? [:destructure, nil] : [kind, parameter]
      end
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

    def reserved_shape?(parameters)
      parameters.any? do |kind, parameter|
        [:key, :keyreq].include?(kind) && RESERVED_LOCALS.include?(parameter.to_s)
      end
    end


    def build_reserved_wrapper(name, parameters, kind, captures, frozen_strings)
      hidden = Module.new
      captures.each { |key, value| hidden.const_set("TRUSTMARK_#{key.to_s.upcase}", value) }
      hidden.const_set(:TRUSTMARK_MISSING, MethodShape::MISSING)
      visible = parameters.reject { |parameter_kind, _| parameter_kind == :block }
      header = visible.map do |parameter_kind, parameter|
        case parameter_kind
        when :req then parameter.to_s
        when :opt then "#{parameter} = TRUSTMARK_MISSING"
        when :keyreq then "#{parameter}:"
        when :key then "#{parameter}: TRUSTMARK_MISSING"
        end
      end
      header << "&trustmark_block"
      reads = visible.each_with_index.map do |(_parameter_kind, parameter), index|
        "tmarg#{index} = binding.local_variable_get(:#{parameter})"
      end
      fills = visible.each_with_index.filter_map do |(parameter_kind, parameter), index|
        next unless parameter_kind == :opt || parameter_kind == :key

        "tmarg#{index} = Trustmark::MethodShape.apply_default(tmarg#{index}, TRUSTMARK_MISSING, TRUSTMARK_DEFAULTS, #{parameter.inspect}, TRUSTMARK_FROZEN)"
      end
      args = visible.empty? ? "[]" : "[#{visible.each_index.map { |index| "tmarg#{index}" }.join(", ")}]"
      forwarded = visible.each_with_index.map do |(parameter_kind, parameter), index|
        [:key, :keyreq].include?(parameter_kind) ? "#{parameter}: tmarg#{index}" : "tmarg#{index}"
      end.join(", ")
      body = case kind
      when :signed
        "Trustmark::Internal.invoke(self, TRUSTMARK_OWNER, #{name.inspect}, #{args}, trustmark_block, TRUSTMARK_CAPTURED, TRUSTMARK_DEFINITION)"
      when :validator
        "current = Trustmark::Internal.callable_implementation(TRUSTMARK_OWNER, #{name.inspect}); Trustmark::Internal.run_contract(self, TRUSTMARK_OWNER, #{name.inspect}, #{args}, trustmark_block) { current.bind_call(self, #{forwarded}, &trustmark_block) }"
      when :stateful
        "Trustmark::Internal.run_stateful_contract(self, TRUSTMARK_OWNER, #{name.inspect}, #{args}, TRUSTMARK_DEFINITION, TRUSTMARK_PARAMETERS) { TRUSTMARK_CAPTURED.bind_call(self, #{forwarded}, &trustmark_block) }"
      else
        "TRUSTMARK_DEFINITION.check_before_shaped(self, #{name.inspect}, #{args}, TRUSTMARK_PARAMETERS); result = TRUSTMARK_CAPTURED.bind_call(self, #{forwarded}, &trustmark_block); TRUSTMARK_DEFINITION.check_after_shaped(self, #{name.inspect}, #{args}, result, TRUSTMARK_PARAMETERS); result"
      end
      prefix = frozen_strings.nil? ? "" : "# frozen_string_literal: #{frozen_strings}\n"
      hidden.module_eval("#{prefix}def #{name}(#{header.join(", ")})\n#{(reads + fills).join("\n")}\n#{body}\nend", SOURCE, 1)
      hidden.instance_method(name)
    end

    def build_wrapper_proc(header, call, values, frozen_strings = nil)
      scope = binding
      values.each { |local, value| scope.local_variable_set(local.to_sym, value) }
      prefix = frozen_strings.nil? ? "" : "# frozen_string_literal: #{frozen_strings}\n"
      eval("#{prefix}proc { |#{header}| #{call} }", scope, SOURCE, 1)
    end

    def shaped_parameters?(parameters)
      parameters.any? { |kind, _| [:opt, :key, :keyreq].include?(kind) }
    end

    def default_fill(parameters, locals, missing_name, defaults_name, frozen_name)
      index = 0
      statements = []
      parameters.each do |kind, name|
        next if kind == :block

        local = locals[index]
        index += 1
        next unless kind == :opt || kind == :key

        statements << "#{local} = Trustmark::MethodShape.apply_default(#{local}, #{missing_name}, #{defaults_name}, #{name.inspect}, #{frozen_name})"
      end
      statements.empty? ? "" : "#{statements.join("; ")}; "
    end

    def shaped_header(parameters, missing_name)
      visible = parameters.reject { |kind, _| kind == :block }
      names = visible.map(&:last)
      unless names.all? { |parameter| parameter && parameter.to_s.match?(PARAMETER_NAME) }
        raise DeclarationError, "Trustmark supports required and optional positional parameters and keyword parameters"
      end

      used = []
      locals = names.each_with_index.map do |name, index|
        local = wrapper_local(name, index)
        local = unused_local("tmarg#{index}", used) if used.include?(local)
        used << local
        local
      end
      parts = visible.each_with_index.map do |(kind, name), index|
        local = locals[index]
        keyword = name.to_s
        case kind
        when :req then local
        when :opt then "#{local} = #{missing_name}"
        when :keyreq then local == keyword ? "#{keyword}:" : "#{keyword}: #{local}"
        when :key then local == keyword ? "#{keyword}: #{missing_name}" : "#{keyword}: #{local} = #{missing_name}"
        end
      end
      used = locals.dup
      block = unused_local("__trustmark_block", used)
      used << block
      owner = unused_local("__trustmark_owner", used)
      [(parts + ["&#{block}"]).join(", "), locals, block, owner]
    end

    def forwarded_arguments(parameters, locals)
      positional = []
      keywords = []
      index = 0
      parameters.each do |kind, name|
        next if kind == :block

        local = locals[index]
        index += 1
        if [:key, :keyreq].include?(kind)
          keywords << "#{name}: #{local}"
        else
          positional << local
        end
      end
      (positional + keywords).join(", ")
    end

    def bind_captured(captured, receiver, args, block, parameters)
      unless shaped_parameters?(parameters || []) && parameters.any? { |kind, _| [:key, :keyreq].include?(kind) }
        return captured.bind_call(receiver, *args, &block)
      end

      positional = []
      keywords = {}
      index = 0
      parameters.each do |kind, name|
        next if kind == :block

        value = args[index]
        index += 1
        if [:key, :keyreq].include?(kind)
          keywords[name] = value
        else
          positional << value
        end
      end
      captured.bind_call(receiver, *positional, **keywords, &block)
    end

    def parameter_defaults(owner, name, parameters)
      state = owner.instance_variable_get(:@trustmark_wrapper_state) || {}
      previous = state[name]
      return [previous[:defaults], previous[:frozen_strings]] if previous && previous[:defaults] && !parameters.any? { |kind, _| kind == :opt || kind == :key }

      current = owner.instance_method(name) rescue nil
      original_name = current.original_name if current.respond_to?(:original_name)
      if original_name && original_name != name
        source = state[original_name]
        if source
          return [source[:defaults], source[:frozen_strings]] if source[:defaults]
          return MethodShape.defaults(source[:original_method], parameters) if source[:original_method]
        end
      end

      method = (owner.instance_variable_get(:@trustmark_user_methods) || {})[name] || owner_implementation(owner, name)
      MethodShape.defaults(method, parameters)
    end

    RESERVED_LOCALS = %w[
      alias and begin break case class def defined? do else elsif end ensure false for if in
      module next nil not or redo rescue retry return self super then true undef unless until
      when while yield
    ].freeze

    def wrapper_local(name, index)
      text = name.to_s
      return text if text.match?(PARAMETER_NAME) && !RESERVED_LOCALS.include?(text)

      "tmarg#{index}"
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
      mode != "standard"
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

    def prepended_defines?(owner, name)
      owner.ancestors.take_while { |ancestor| !ancestor.equal?(owner) }.any? do |mod|
        PUBLIC_DEFINED.bind_call(mod, name) || PRIVATE_DEFINED.bind_call(mod, name) || PROTECTED_DEFINED.bind_call(mod, name)
      end
    end

    def reject_pending_signed_prepend!(owner, name)
      return unless prepended_defines?(owner, name)
      return unless owner.instance_variable_get(:@trustmark_pending) || (owner.instance_variable_get(:@trustmark_contracts) || {})[name]
      return unless SorbetAdapter.sig_proc(owner, name)

      SorbetAdapter.consume_pending_declaration
      raise DeclarationError, "Trustmark does not support a Sorbet sig on #{name} when a module is prepended"
    end

    def reject_signed_prepend!(owner, name)
      return unless prepended_defines?(owner, name)

      SorbetAdapter.consume_pending_declaration
      SorbetAdapter.clear_failed_sig(owner, name)
      SorbetAdapter.drop_sig_wrapper(owner, name)
      raise DeclarationError, "Trustmark does not support a Sorbet sig on #{name} when a module is prepended"
    end

    def wrap_module_function(owner, name)
      return unless module_function_entry?(owner, name)

      definition = (owner.instance_variable_get(:@trustmark_contracts) || {})[name]
      return unless definition

      remember_module_function(owner, name)
      apply_module_function(owner, name)
    end

    # A class method can share a name with a contracted instance method.
    # Only a real module-function copy, or a name already recorded as one,
    # may reuse the instance implementation on the singleton class.
    def module_function_entry?(owner, name)
      return true if module_function_copy?(owner, name)

      recorded = owner.instance_variable_get(:@trustmark_module_functions)
      recorded && recorded[name] && singleton_contract_wrapper?(owner, name)
    end

    def remember_module_function(owner, name)
      recorded = owner.instance_variable_get(:@trustmark_module_functions) || {}
      recorded[name] = true
      owner.instance_variable_set(:@trustmark_module_functions, recorded)
    end

    def unsupported_individual_object_message(owner)
      "Trustmark does not support contracts on individual objects (#{receiver_description(owner)}); Trustmark contracts support classes and modules"
    end

    def receiver_description(owner)
      klass = ::Kernel.instance_method(:class).bind_call(owner)
      name = ::Module.instance_method(:name).bind_call(klass)
      return name if name && !name.empty?

      "an instance of an anonymous class"
    rescue StandardError
      "an individual object"
    end

    def module_function_signature(owner, name)
      return unless owner.is_a?(Module) && owner.singleton_class?

      attached = owner.attached_object
      return unless attached.is_a?(Module)

      SorbetAdapter.signature_for_instance_method(attached, name)
    rescue TypeError
      nil
    end

    def singleton_contract_wrapper?(owner, name)
      state = owner.singleton_class.instance_variable_get(:@trustmark_wrapper_state)
      state && state[name]
    end

    def module_function_copy?(owner, name)
      return false unless ::Module === owner
      return false unless PRIVATE_DEFINED.bind_call(owner, name, false)
      return false unless PUBLIC_DEFINED.bind_call(owner.singleton_class, name)

      instance = owned_method(owner, name)
      implementation = owner_implementation(owner, name)
      user = (owner.instance_variable_get(:@trustmark_user_methods) || {})[name]
      singleton = owner.singleton_class.instance_method(name)
      return false unless instance && implementation

      candidates = [instance, implementation, user].compact
      candidates.any? do |method|
        method.original_name == singleton.original_name && method.source_location == singleton.source_location
      end
    rescue NameError
      false
    end

    module_function(
      :attach, :wrapper_current?, :ensure_wrapped, :flush_rewrap, :owned_method, :remember_redefined_method, :restore_redefined_method, :preserve_signature_after_redefinition, :remember_signature, :on_method_added, :remember_user_method,
      :on_singleton_method_added, :install, :install_wrapper, :invoke, :run_contract, :build_validator,
      :callable_implementation, :owner_implementation, :preserved_visibility, :current_implementation,
      :apply_module_function, :alias_method?, :method_parameters, :normalize_parameters, :wrapper_header, :unused_local,
      :build_wrapper_proc, :fail_closed, :reject_unpreservable_sig!, :unpreservable_signature?,
      :reject_later_modifiers!, :source_parameters,
      :owner_visibility, :prepended_defines?, :reject_pending_signed_prepend!, :reject_signed_prepend!, :wrap_module_function, :module_function_copy?, :singleton_contract_wrapper?,
      :module_function_entry?, :remember_module_function, :module_function_signature, :unsupported_individual_object_message, :receiver_description,
      :prepare_class_methods, :shaped_parameters?, :shaped_header, :forwarded_arguments, :bind_captured, :parameter_defaults,
      :default_fill, :wrapper_local, :reserved_shape?, :build_reserved_wrapper, :install_required_positional_wrapper,
      :register_invariant_owner, :own_invariants?, :ancestor_invariant_owners, :cached_invariants_valid?,
      :cache_ancestor_invariants, :owner_has_invariants?, :stateful_wrapper_needed?, :check_invariants,
      :on_module_hook, :on_extended_hook, :on_ancestors_changed,
      :rewrap_for_invariants, :rewrap_owner_contracts, :run_stateful_contract, :invoke_stale,
      :run_before_hooks, :record_invariant_owner, :check_recorded_invariants, :decrement_active
    )
  end
end
