# frozen_string_literal: true

module Trustmark
  # Recovers literal default values for optional parameters. Both gems use
  # this Ripper classifier, which is part of the standard library, so the
  # runtime gem stays dependency-free and the two load paths cannot disagree.
  # The classifier returns a Ruby value: a frozen literal, or a marker that
  # the wrapper replaces with a fresh [] or {} on each call.
  module MethodShape
    MISSING = Object.new.freeze
    EMPTY_ARRAY = Object.new.freeze
    EMPTY_HASH = Object.new.freeze
    NOT_LITERAL = Object.new.freeze

    module_function

    def defaults(method, parameters)
      needed = parameters.select { |kind, _| kind == :opt || kind == :key }
      return [{}, false] if needed.empty?

      path, line = method&.source_location
      unless path && line && File.file?(path)
        raise DeclarationError, "Trustmark cannot recover literal defaults without method source"
      end

      found = ripper_defaults(path, method)
      unless found
        raise DeclarationError, "Trustmark cannot recover literal defaults without method source"
      end

      values = {}
      needed.each do |_kind, name|
        unless found.key?(name)
          raise DeclarationError, "Trustmark supports literal default values only"
        end
        literal = found[name]
        if literal.equal?(NOT_LITERAL)
          raise DeclarationError, "Trustmark supports literal default values only"
        end
        values[name] = literal
      end
      [values, frozen_string_file?(path)]
    end

    def apply_default(value, missing, defaults, name, frozen_strings)
      return value unless value.equal?(missing)

      stored = defaults.fetch(name)
      return [] if stored.equal?(EMPTY_ARRAY)
      return {} if stored.equal?(EMPTY_HASH)
      return stored.dup if stored.is_a?(String) && !frozen_strings

      stored
    end

    def frozen_string_file?(path)
      header = +""
      File.foreach(path) do |line|
        text = line.sub(/\A\uFEFF/, "")
        stripped = text.strip
        next if header.empty? && stripped.start_with?("#!")
        break unless stripped.empty? || stripped.start_with?("#")

        header << line
      end
      eval("#{header}\n\"trustmark-frozen-probe\"").frozen?
    rescue Errno::ENOENT, SyntaxError
      false
    end

    def declared_singleton_method?(method, owner = nil)
      frames = caller_locations(1, 64) || []
      return false if frames.any? { |location| generated_singleton_frame?(location) }

      name = method.original_name
      unless eval_compiled_method?(method)
        return true if singleton_def_at?(method.source_location, name)
        return true if frames.any? { |location| singleton_def_at?([location.path, location.lineno], name) }
      end

      eval_frame = frames.find { |location| EVAL_FRAME_LABELS.include?(location.base_label) }
      if eval_frame
        # An eval-string alias names its original method, not the method it
        # creates. Reject it even when the string also declares a method with
        # the alias's name, such as a declaration in an unexecuted branch.
        return false if method.name != method.original_name
        # An eval chunk can claim the file and line of a real class_eval call
        # without running that call. Reject it when another eval frame is on
        # the stack, so only the class_eval call itself can resolve.
        return false if eval_chunk_context_outside?(frames, eval_frame)
        return true if eval_source_declares_singleton?(method, eval_frame, method.name)

        # A top-level script run without a source file (for example ruby -e)
        # can still declare singleton methods inside a class_eval block.
        path, line = method.source_location
        if path && line && eval_frame.path == path && !File.file?(path) &&
            !path.start_with?("(eval") &&
            !eval_chunk_context_outside?(frames, eval_frame) &&
            !eval_compiled_in_chunk?(method, frames)
          return true
        end
        return false
      end

      path = method.source_location&.first
      return false if path && File.file?(path)

      frames.none? { |location| File.file?(location.path) && !location.path.include?("/lib/trustmark/") }
    end

    EVAL_FRAME_LABELS = %w[class_eval module_eval].freeze
    EVAL_BLOCK_FRAME_LABELS = %w[class_eval module_eval instance_eval].freeze
    EVAL_CHUNK_FRAME_LABELS = %w[eval instance_eval class_eval module_eval].freeze

    GENERATED_SINGLETON_FRAME_LABELS = %w[
      define_singleton_method define_method attr attr_reader attr_writer attr_accessor alias_method
    ].freeze

    def eval_chunk_frame?(location)
      return false if eval_block_eval_frame?(location)

      EVAL_CHUNK_FRAME_LABELS.include?(location.base_label) || location.path.to_s.start_with?("(eval")
    end

    def eval_block_eval_frame?(location)
      label = location.base_label
      return false unless EVAL_BLOCK_FRAME_LABELS.include?(label)

      path = location.path
      line = location.lineno
      return false unless path && line && File.file?(path)

      require "ripper"
      source = read_source(path)
      return false unless source

      sexp = Ripper.sexp(source)
      return false unless sexp
      return false unless eval_ident_occurrences_at(sexp, line, label) == 1

      eval_block_eval_call_at?(sexp, line, label)
    rescue Errno::ENOENT, SyntaxError, SystemCallError, ArgumentError, EncodingError, SystemStackError
      false
    end

    def eval_ident_occurrences_at(node, line, label)
      return 0 unless node.is_a?(Array)

      count = if node[0] == :@ident && node[1] == label &&
          node[2].is_a?(Array) && node[2][0] == line
        1
      else
        0
      end
      node.each { |child| count += eval_ident_occurrences_at(child, line, label) if child.is_a?(Array) }
      count
    end

    def eval_block_eval_call_at?(node, line, label)
      return false unless node.is_a?(Array)

      case node[0]
      when :method_add_block
        return true if eval_plain_block_call_at?(node[1], line, label)
      when :method_add_arg
        if eval_call_name_token_at_line?(node[1], line, label) && eval_block_pass_only_arguments?(node[2])
          return true
        end
      when :command
        if eval_ident_token_at_line?(node[1], line, label) && eval_block_pass_only_arguments?(node[2])
          return true
        end
      when :command_call
        if eval_ident_token_at_line?(node[3], line, label) && eval_block_pass_only_arguments?(node[4])
          return true
        end
      end

      node.each do |child|
        return true if child.is_a?(Array) && eval_block_eval_call_at?(child, line, label)
      end
      false
    end

    def eval_plain_block_call_at?(call, line, label)
      return false unless call.is_a?(Array)

      case call[0]
      when :call, :vcall, :fcall
        eval_call_name_token_at_line?(call, line, label)
      when :method_add_arg
        eval_plain_block_call_at?(call[1], line, label) && eval_empty_arguments?(call[2])
      else
        false
      end
    end

    def eval_call_name_token_at_line?(call, line, label)
      case call[0]
      when :call
        eval_ident_token_at_line?(call[3], line, label)
      when :vcall, :fcall
        eval_ident_token_at_line?(call[1], line, label)
      else
        false
      end
    end

    def eval_ident_token_at_line?(token, line, label)
      token.is_a?(Array) && token[0] == :@ident && token[1] == label &&
        token[2].is_a?(Array) && token[2][0] == line
    end

    def eval_empty_arguments?(arguments)
      return true if arguments.nil? || arguments == []
      return false unless arguments.is_a?(Array)
      return true if arguments[0] == :arg_paren && (arguments[1].nil? || arguments[1] == [])
      return false unless arguments[0] == :arg_paren || arguments[0] == :args_add_block

      inner = arguments[0] == :arg_paren ? arguments[1] : arguments
      return false unless inner.is_a?(Array) && inner[0] == :args_add_block

      inner[1].is_a?(Array) && inner[1].empty? && (inner[2] == false || inner[2].nil?)
    end

    def eval_block_pass_only_arguments?(arguments)
      arguments = arguments[1] if arguments.is_a?(Array) && arguments[0] == :arg_paren
      return false unless arguments.is_a?(Array) && arguments[0] == :args_add_block

      arguments[1].is_a?(Array) && arguments[1].empty? && arguments[2].is_a?(Array)
    end

    def eval_chunk_context_outside?(frames, eval_frame)
      eval_index = frames.index { |location| location.equal?(eval_frame) }
      return true unless eval_index
      return true if frames[0...eval_index].any? { |location| eval_chunk_frame?(location) }

      frames[(eval_index + 1)..].each do |location|
        break if eval_load_boundary_frame?(location)
        return true if eval_chunk_frame?(location)
      end
      false
    end

    def eval_load_boundary_frame?(location)
      label = location.base_label
      label == "load" || label == "require" || label == "<top (required)>"
    end

    def generated_singleton_frame?(location)
      return false unless GENERATED_SINGLETON_FRAME_LABELS.include?(location.base_label)

      wrapper_path = sorbet_wrapper_path
      !(wrapper_path && location.path == wrapper_path)
    end

    def sorbet_wrapper_path
      return nil unless defined?(T::Private::ClassUtils)

      T::Private::ClassUtils.method(:def_with_visibility).source_location&.first
    rescue NameError, NoMethodError, TypeError
      nil
    end

    def eval_source_declares_singleton?(method, eval_frame, name)
      path = eval_frame.path
      line = eval_frame.lineno
      return false unless path && line && File.file?(path)

      require "ripper"
      source = read_source(path)
      return false unless source

      sexp = Ripper.sexp(source)
      return false unless sexp

      context = { source: source, records: nil }
      calls = eval_call_sources(sexp, line, context)
      return false if calls.empty?

      calls.all? do |call|
        target = eval_target_path(method, eval_frame, call)
        next false unless target && File.file?(target) && read_source(target)

        eval_content_declares_singleton?(call[:source], name)
      end
    rescue Errno::ENOENT, SyntaxError, SystemCallError, ArgumentError, EncodingError, SystemStackError
      false
    end

    def eval_call_sources(node, line, context, calls = [], parents = [])
      return calls unless node.is_a?(Array)

      arguments = eval_call_arguments_at(node, line)
      if arguments
        args = eval_call_arguments(arguments)
        position = eval_first_position(args[0]) || [line, 0]
        previous_limit = context[:identifier_limit]
        context[:identifier_limit] = position
        begin
          source = args.empty? ? nil : eval_source_value(args[0], context, position, parents)
        ensure
          context[:identifier_limit] = previous_limit
        end
        calls << { source: source, file_argument: args[1] }
      end

      parents.push(node)
      node.each do |child|
        eval_call_sources(child, line, context, calls, parents) if child.is_a?(Array)
      end
      parents.pop
      calls
    end

    def eval_call_arguments_at(node, line)
      case node[0]
      when :method_add_arg
        node[2] if eval_call_target_at?(node[1], line)
      when :command
        node[2] if eval_token_at_line?(node[1], line)
      when :command_call
        node[4] if eval_token_at_line?(node[3], line)
      end
    end

    def eval_call_target_at?(call, line)
      return false unless call.is_a?(Array)

      case call[0]
      when :fcall
        eval_token_at_line?(call[1], line)
      when :call
        eval_token_at_line?(call[3], line)
      else
        false
      end
    end

    def eval_token_at_line?(token, line)
      token.is_a?(Array) && token[0] == :@ident && EVAL_FRAME_LABELS.include?(token[1]) &&
        token[2].is_a?(Array) && token[2][0] == line
    end

    def eval_call_arguments(node)
      return [] unless node.is_a?(Array)

      case node[0]
      when :arg_paren
        eval_call_arguments(node[1])
      when :args_add_block
        node[1].is_a?(Array) ? node[1] : []
      else
        []
      end
    end

    def static_string_value(node)
      return nil unless node.is_a?(Array) && node[0] == :string_literal

      content = node[1]
      return nil unless content.is_a?(Array) && content[0] == :string_content

      value = +""
      content.drop(1).each do |part|
        return nil unless part.is_a?(Array) && part[0] == :@tstring_content

        value << part[1]
      end
      value
    end

    EVAL_CONDITIONAL_TAGS = %i[
      if if_mod unless unless_mod case when in while while_mod until until_mod for
      rescue rescue_mod
    ].freeze
    EVAL_SCOPE_TAGS = %i[def defs class module sclass program].freeze
    EVAL_BLOCK_TAGS = %i[do_block brace_block lambda].freeze
    EVAL_CONSTANT_SCOPE_TAGS = %i[class module sclass program].freeze
    EVAL_SOURCE_TOKEN_TYPES = %i[@ident @const @ivar @cvar @gvar].freeze
    EVAL_REFERENCE_TOKEN_TYPES = %i[@ident @const].freeze
    EVAL_STRING_METHODS = %w[freeze dup to_s].freeze
    # Methods that read a resolved String without retaining an alias that
    # could later be mutated.
    EVAL_IDENTIFIER_SAFE_METHODS = %w[
      freeze dup clone + length size bytesize empty? include? start_with?
      end_with? match? eql? equal? frozen? encoding valid_encoding?
      ascii_only? hash inspect
    ].freeze
    # Interpolated spans are replaced with a non-identifier expression so they
    # cannot form a singleton method name or receiver in the reconstructed source.
    EVAL_PLACEHOLDER = "(nil)".freeze

    def eval_source_value(node, context, position, parents = [])
      return nil unless node.is_a?(Array)

      case node[0]
      when :string_literal
        eval_string_template(node, context)
      when :string_concat
        parts = node.drop(1).map do |part|
          eval_source_value(part, context, eval_first_position(part) || position, parents)
        end
        parts.empty? || parts.any?(&:nil?) ? nil : parts.join
      when :binary
        return nil unless node.length == 4 && node[2] == :+

        left = eval_source_value(node[1], context, eval_first_position(node[1]) || position, parents)
        right = eval_source_value(node[3], context, eval_first_position(node[3]) || position, parents)
        left && right ? left + right : nil
      when :paren
        statement = eval_parenthesized_statement(node)
        statement && eval_source_value(statement, context, position, parents)
      when :var_ref
        token = node[1]
        return nil unless token.is_a?(Array) && EVAL_REFERENCE_TOKEN_TYPES.include?(token[0])

        eval_identifier_template(token, context, token[2] || position, parents)
      when :top_const_ref
        token = node[1]
        return nil unless token.is_a?(Array) && token[0] == :@const

        eval_identifier_template(token, context, token[2] || position, parents, top_level: true)
      when :call
        method = node[3]
        return nil unless node.length == 4 && method.is_a?(Array) && method[0] == :@ident &&
          EVAL_STRING_METHODS.include?(method[1])

        eval_source_value(node[1], context, eval_first_position(node[1]) || position, parents)
      end
    end

    def eval_identifier_template(token, context, position, parents, top_level: false)
      name = token[1]
      return nil unless name.is_a?(String) && !name.empty? && position.is_a?(Array)

      scopes =
        if top_level
          [parents.reverse.find { |node| node[0] == :program }].compact
        elsif token[0] == :@const
          eval_constant_scopes(parents)
        else
          [eval_enclosing_scope(parents)].compact
        end

      scopes.each do |scope|
        candidates = eval_scope_assignments(scope, name, position, parents)
        candidates = eval_unshadowed_candidates(candidates, name, parents) if token[0] == :@ident
        next if candidates.empty?

        return nil unless candidates.length == 1

        candidate = candidates.first
        value = candidate[:value]
        return nil unless value
        return nil if eval_identifier_mutated?(scope, name, token[0], candidate, position,
                                               context[:identifier_limit] || position, parents)

        key = [scope.object_id, candidate[:position], name]
        resolving = (context[:resolving] ||= {})
        return nil if resolving.key?(key)

        resolving[key] = true
        begin
          value_position = eval_first_position(value) || candidate[:position]
          value_source = eval_source_value(value, context, value_position, parents)
        ensure
          resolving.delete(key)
        end
        return value_source
      end
      nil
    end

    def eval_unshadowed_candidates(candidates, name, parents)
      shadow_position = eval_block_param_position(name, parents)
      return candidates unless shadow_position

      candidates.select { |candidate| !eval_position_before?(candidate[:position], shadow_position) }
    end

    def eval_block_param_position(name, parents)
      block = parents.reverse.find { |node| eval_block_binds_name?(node, name) }
      return nil unless block

      tokens = eval_parameter_tokens(block[1])
      tokens.select { |token| token[1] == name }
            .filter_map { |token| token[2] }
            .min_by { |position| position }
    end

    def eval_block_binds_name?(node, name)
      return false unless node.is_a?(Array)

      params =
        case node[0]
        when :do_block, :brace_block
          block_var = node[1]
          return false unless block_var.is_a?(Array) && block_var[0] == :block_var

          block_var[1]
        when :lambda
          node[1]
        end
      return false unless params.is_a?(Array)

      eval_parameter_tokens(params).any? { |token| token[1] == name }
    end

    def eval_parameter_tokens(node, tokens = [])
      return tokens unless node.is_a?(Array)

      tokens << node if node[0] == :@ident
      node.each { |child| eval_parameter_tokens(child, tokens) if child.is_a?(Array) }
      tokens
    end

    def eval_scope_assignments(scope, name, position, parents = [])
      found = []
      collect_eval_assignments(scope, scope, name, found, false, parents)
      found.select { |candidate| eval_position_before?(candidate[:position], position) }
    end

    def collect_eval_assignments(node, root, name, found, conditional = false, parents = nil)
      return unless node.is_a?(Array)
      return if !node.equal?(root) && EVAL_SCOPE_TAGS.include?(node[0])
      # Assignments inside a block that does not contain the reference are
      # block-local and do not shadow the enclosing scope's binding.
      if parents && !node.equal?(root) && EVAL_BLOCK_TAGS.include?(node[0]) &&
          !parents.any? { |parent| parent.equal?(node) }
        return
      end

      conditional ||= EVAL_CONDITIONAL_TAGS.include?(node[0]) ||
        (node[0] == :binary && %w[&& || and or].include?(node[2]))
      case node[0]
      when :assign
        if eval_var_field_name(node[1]) == name
          found << {
            value: conditional ? nil : node[2],
            position: eval_first_position(node[1])
          }
        end
      when :opassign, :massign
        if eval_assignment_target_contains?(node[1], name)
          found << { value: nil, position: eval_first_position(node[1]) }
        end
      end

      node.each do |child|
        collect_eval_assignments(child, root, name, found, conditional, parents) if child.is_a?(Array)
      end
    end

    def eval_var_field_name(node)
      return nil unless node.is_a?(Array) && node[0] == :var_field

      token = node[1]
      token[1] if token.is_a?(Array) && EVAL_SOURCE_TOKEN_TYPES.include?(token[0])
    end

    def eval_assignment_target_contains?(node, name)
      return false unless node.is_a?(Array)
      return true if eval_var_field_name(node) == name

      node.any? { |child| child.is_a?(Array) && eval_assignment_target_contains?(child, name) }
    end

    EVAL_REPEAT_TAGS = %i[while while_mod until until_mod for do_block brace_block lambda].freeze

    # A resolved binding only proves the evaluated source when the value stays
    # the same literal until the eval call. Reject any other write, mutation,
    # aliasing use, or method call that could change or retain the String.
    # Constants can be mutated by helper methods defined anywhere in the scope,
    # and locals can be overwritten after a call site that runs in a repeating
    # context before the next iteration reaches the call.
    def eval_identifier_mutated?(scope, name, token_type, candidate, use_position, limit, parents = [])
      limit = use_position if eval_position_before?(limit, use_position)
      constant = token_type == :@const
      repeated = !constant && parents.any? { |node| EVAL_REPEAT_TAGS.include?(node[0]) }
      uses = []
      collect_eval_identifier_uses(scope, scope, name, token_type, uses, [], false, constant)
      uses.any? do |entry|
        position = entry[:token][2]
        next false unless position.is_a?(Array)
        next false if entry[:node][0] == :var_field && position == candidate[:position]
        next false if position == use_position

        relevant =
          if constant
            true
          elsif eval_position_before?(position, candidate[:position])
            false
          elsif repeated
            true
          else
            eval_position_in_range?(position, candidate[:position], limit)
          end
        next false unless relevant

        !eval_safe_identifier_use?(entry)
      end
    end

    def collect_eval_identifier_uses(node, root, name, token_type, uses, parents, assignment_target,
                                     include_nested_scopes = false)
      return unless node.is_a?(Array)
      return if !node.equal?(root) &&
                ((EVAL_SCOPE_TAGS.include?(node[0]) && !include_nested_scopes) ||
                 (!EVAL_SCOPE_TAGS.include?(node[0]) && EVAL_BLOCK_TAGS.include?(node[0]) &&
                  eval_block_binds_name?(node, name)))

      tag = node[0]
      if %i[var_ref top_const_ref var_field].include?(tag)
        token = node[1]
        if token.is_a?(Array) && token[0] == token_type && token[1] == name
          uses << { node: node, token: token, parents: parents, assignment_target: assignment_target }
        end
      end

      next_parents = parents + [node]
      node.each_with_index do |child, index|
        next unless child.is_a?(Array)

        child_target =
          case tag
          when :assign, :opassign, :massign
            index == 1
          else
            assignment_target
          end
        collect_eval_identifier_uses(child, root, name, token_type, uses, next_parents, child_target,
                                     include_nested_scopes)
      end
    end

    def eval_safe_identifier_use?(entry)
      return false if entry[:assignment_target]

      node = entry[:node]
      parent = entry[:parents].last
      return false unless parent

      case parent[0]
      when :call, :command_call
        return false unless parent[1].equal?(node)

        method = parent[3]
        method.is_a?(Array) && method[0] == :@ident && EVAL_IDENTIFIER_SAFE_METHODS.include?(method[1])
      when :binary
        !(parent[1].equal?(node) && parent[2] == :<<)
      when :aref, :string_embexpr, :paren
        true
      else
        false
      end
    end

    def eval_position_in_range?(position, earlier, later)
      return false unless position.is_a?(Array) && earlier.is_a?(Array) && later.is_a?(Array)

      (position[0] > earlier[0] || (position[0] == earlier[0] && position[1] >= earlier[1])) &&
        (position[0] < later[0] || (position[0] == later[0] && position[1] <= later[1]))
    end

    def eval_enclosing_scope(parents)
      parents.reverse.find { |node| EVAL_SCOPE_TAGS.include?(node[0]) }
    end

    def eval_constant_scopes(parents)
      parents.reverse.select { |node| EVAL_CONSTANT_SCOPE_TAGS.include?(node[0]) }
    end

    def eval_position_before?(earlier, later)
      return false unless earlier.is_a?(Array) && later.is_a?(Array)

      earlier[0] < later[0] || (earlier[0] == later[0] && earlier[1] < later[1])
    end

    def eval_first_position(node)
      return nil unless node.is_a?(Array)

      if node[0].is_a?(Symbol) && node[0].to_s.start_with?("@") &&
         node[2].is_a?(Array) && node[2][0].is_a?(Integer) && node[2][1].is_a?(Integer)
        return node[2]
      end

      node.each do |child|
        found = eval_first_position(child)
        return found if found
      end
      nil
    end

    def eval_string_template(node, context)
      content = node[1]
      return nil unless content.is_a?(Array) && content[0] == :string_content
      return String.new(encoding: context[:source].encoding) if content.length == 1

      build_eval_string_records(context)
      record = eval_string_record(content, context)
      return nil unless record

      eval_record_template(record, context)
    end

    def build_eval_string_records(context)
      return if context[:records]

      source = context[:source]
      raw = source.b
      offsets = eval_line_offsets(raw)
      tokens = []
      Ripper.lex(source).each do |(position, event, text)|
        start = eval_offset(offsets, position)
        next unless start

        tokens << {
          index: tokens.length, position: position, event: event, text: text,
          start: start, finish: start + text.bytesize
        }
      end

      records = []
      content_map = {}
      strings = []
      heredocs = []

      tokens.each do |token|
        case token[:event]
        when :on_tstring_beg
          record = {
            kind: :string, beg_text: token[:text], begin_offset: token[:start], open_offset: token[:start],
            spans: [], depth: 0
          }
          strings << record
          records << record
        when :on_tstring_end
          record = strings.pop
          record[:end_offset] = token[:finish] if record.is_a?(Hash)
        when :on_symbeg
          # Quoted symbols such as :"foo" and %s(foo) close with on_tstring_end
          # without a matching on_tstring_beg.
          strings << :nested_literal if token[:text].bytesize > 1
        when :on_backtick, :on_qwords_beg, :on_words_beg, :on_qsymbols_beg, :on_symbols_beg
          strings << :nested_literal
        when :on_heredoc_beg
          record = {
            kind: :heredoc, beg_text: token[:text], beg_position: token[:position],
            marker: eval_heredoc_marker(token[:text]), open_offset: token[:start],
            spans: [], depth: 0
          }
          heredocs << record
          records << record
        when :on_heredoc_end
          marker = token[:text].strip
          index = heredocs.index { |candidate| candidate[:marker] == marker }
          record = index ? heredocs.delete_at(index) : heredocs.shift
          if record
            record[:heredoc_end_start] = token[:start]
            record[:end_offset] = token[:finish]
          end
        when :on_tstring_content
          record = eval_active_record(strings, heredocs)
          content_map[token[:start]] = record if record
        when :on_embexpr_beg
          record = eval_active_record(strings, heredocs)
          if record
            record[:span_start] = token[:start] if record[:depth].zero?
            record[:depth] += 1
          end
        when :on_embexpr_end
          record = eval_active_record(strings, heredocs)
          next unless record && record[:depth].positive?

          record[:depth] -= 1
          if record[:depth].zero? && record[:span_start]
            record[:spans] << [record[:span_start], token[:finish]]
            record[:span_start] = nil
          end
        when :on_embvar
          record = eval_active_record(strings, heredocs)
          following = tokens[token[:index] + 1]
          record[:spans] << [token[:start], following[:finish]] if record && following
        end
      end

      records.select { |record| record[:kind] == :heredoc }
        .group_by { |record| record[:beg_position][0] }
        .each_value do |group|
          # Heredoc bodies opened on the same line appear in opener order.
          body_start = offsets[group.first[:beg_position][0]]
          group.sort_by { |record| record[:beg_position][1] }.each do |record|
            body_end = record[:heredoc_end_start]
            break unless body_start && body_end && body_end >= body_start

            record[:body_start] = body_start
            record[:body_end] = body_end
            body_start = record[:end_offset]
          end
        end

      context[:raw] = raw
      context[:offsets] = offsets
      context[:records] = records
      context[:content_map] = content_map
    end

    def eval_active_record(strings, heredocs)
      string = strings.reverse_each.find { |entry| entry.is_a?(Hash) }
      heredoc = eval_active_heredoc(heredocs)
      return string if heredoc.nil?
      return heredoc if string.nil?

      string[:open_offset] > heredoc[:open_offset] ? string : heredoc
    end

    def eval_active_heredoc(heredocs)
      return nil if heredocs.empty?

      latest = heredocs.map { |record| record[:beg_position][0] }.max
      heredocs.find { |record| record[:beg_position][0] == latest }
    end

    def eval_heredoc_marker(beg_text)
      modifier = beg_text[/\A<<([~-]?)/, 1]
      return nil unless modifier

      beg_text[(2 + modifier.length)..].delete_prefix("'").delete_prefix('"').delete_suffix("'").delete_suffix('"')
    end

    def eval_line_offsets(raw)
      offsets = [0]
      index = 0
      while (newline = raw.index("\n".b, index))
        offsets << newline + 1
        index = newline + 1
      end
      offsets
    end

    def eval_offset(offsets, position)
      line, column = position
      return nil unless line.is_a?(Integer) && column.is_a?(Integer) && line >= 1

      start = offsets[line - 1]
      start && start + column
    end

    def eval_string_record(parts, context)
      first_chunk = parts.drop(1).find { |part| part.is_a?(Array) && part[0] == :@tstring_content }
      if first_chunk
        offset = eval_offset(context[:offsets], first_chunk[2])
        record = context[:content_map][offset] if offset
        return record if record
      end

      position = eval_first_position(parts)
      return nil unless position

      offset = eval_offset(context[:offsets], position)
      return nil unless offset

      candidates = context[:records].select do |record|
        start_offset = record[:begin_offset] || record[:body_start]
        end_offset = record[:end_offset] || record[:body_end]
        start_offset && end_offset && offset >= start_offset && offset <= end_offset
      end
      candidates.min_by { |record| record[:begin_offset] || record[:body_start] }
    end

    def eval_record_template(record, context)
      source_encoding = context[:source].encoding
      placeholder = EVAL_PLACEHOLDER.b
      if record[:kind] == :string
        return nil unless record[:end_offset]
        return nil if record[:beg_text].start_with?("`", "%x", "%X")

        bytes = context[:raw].byteslice(record[:begin_offset]...record[:end_offset])
        modified = eval_replace_spans(bytes, record[:begin_offset], record[:spans], placeholder)
      else
        return nil unless record[:body_start] && record[:body_end]

        beg = record[:beg_text]
        return nil if beg.include?("`")

        modifier = beg[/\A<<([~-]?)/, 1]
        return nil unless modifier

        rest = beg[(2 + modifier.length)..]
        single = rest.start_with?("'")
        marker = rest.delete_prefix("'").delete_prefix('"').delete_suffix("'").delete_suffix('"')
        return nil if marker.empty?

        bytes = context[:raw].byteslice(record[:body_start]...record[:body_end])
        body = eval_replace_spans(bytes, record[:body_start], record[:spans], placeholder)
        synthetic = "TRUSTMARK_EVAL_HEREDOC"
        synthetic += "_" while body.split("\n").any? { |line| line.strip == synthetic }
        quoted = single ? "'#{synthetic}'" : synthetic
        modified = +"<<#{modifier}#{quoted}\n".b
        modified << body
        modified << "#{synthetic}\n".b
      end
      modified = modified.force_encoding(source_encoding)

      sexp = Ripper.sexp(modified)
      return nil unless sexp
      return nil if eval_active_interpolation?(sexp)

      value = eval(modified)
      value.is_a?(String) ? value : nil
    rescue SyntaxError, ArgumentError, EncodingError
      nil
    end

    def eval_replace_spans(bytes, origin, spans, placeholder)
      out = +"".b
      finish = origin + bytes.bytesize
      cursor = origin
      spans.select { |start_offset, end_offset| start_offset >= origin && start_offset < finish && end_offset > origin }
           .sort_by(&:first).each do |start_offset, end_offset|
        end_offset = [end_offset, finish].min
        next if end_offset <= cursor

        out << bytes.byteslice(cursor - origin, start_offset - cursor) if start_offset > cursor
        out << placeholder
        cursor = end_offset
      end
      out << bytes.byteslice(cursor - origin, finish - cursor) if cursor < finish
      out
    end

    def eval_active_interpolation?(node)
      return false unless node.is_a?(Array)
      return true if %i[string_embexpr string_dvar xstring_literal].include?(node[0])

      node.any? { |child| child.is_a?(Array) && eval_active_interpolation?(child) }
    end

    def eval_target_path(method, eval_frame, call)
      return method.source_location&.first if eval_compiled_method?(method)

      resolve_eval_file_argument(call[:file_argument], eval_frame.path)
    end

    def resolve_eval_file_argument(node, caller_path)
      return nil unless node.is_a?(Array)

      case node[0]
      when :var_ref
        token = node[1]
        return caller_path if token.is_a?(Array) && token[0] == :@kw && token[1] == "__FILE__"
      when :string_literal
        return static_string_value(node)
      when :paren
        statement = eval_parenthesized_statement(node)
        statement && resolve_eval_file_argument(statement, caller_path)
      end
      nil
    end

    def eval_parenthesized_statement(node)
      statements = node[1]
      return nil unless statements.is_a?(Array) && statements.length == 1

      statement = statements.first
      statement.is_a?(Array) ? statement : nil
    end

    def eval_content_declares_singleton?(content, name)
      return false unless content.is_a?(String)

      require "ripper"
      sexp = Ripper.sexp(content)
      return false unless sexp

      candidates = []
      collect_ripper_callables(sexp, name.to_s, nil, { singleton: false, owner: nil }, candidates, true)
      declarations = candidates.select { |candidate| candidate[:singleton] }
      !declarations.empty? && candidates.length == declarations.length
    rescue SyntaxError, ArgumentError, EncodingError, SystemStackError
      false
    end

    # Methods defined inside an eval string run in an :eval iseq frame; block
    # definitions run in :block frames. Ruby 3.3 cannot turn caller locations
    # into iseqs, so for a file-less script we look for the eval-string frame's
    # label beyond the eval call. That frame can sit past dispatch wrappers
    # such as public_send; a block argument is nested one level deeper and has
    # no matching label further out. A block passed to class_eval/module_eval
    # or an eval-created block passed later is accepted when a live Proc with
    # the immediate caller frame's position contains the declared method's
    # iseq, or when the block delegates the definition to an active helper
    # method whose iseq contains the declared method. Anything else stays
    # fail-closed. No TracePoint instrumentation is needed.
    def eval_compiled_in_chunk?(method, frames)
      if defined?(RubyVM::InstructionSequence)
        sequences = frames.filter_map do |location|
          RubyVM::InstructionSequence.of(location)
        rescue StandardError
          nil
        end
        unless sequences.empty?
          return sequences.any? { |sequence| sequence.to_a[9] == :eval }
        end
      end
      return true unless defined?(RubyVM::AbstractSyntaxTree) && defined?(RubyVM::InstructionSequence)

      sequence = begin
        RubyVM::InstructionSequence.of(method)
      rescue StandardError
        nil
      end
      code_location = sequence&.to_a&.dig(4, :code_location)
      live = eval_live_proc_declares?(method, frames)
      return false if live == true
      return true if live == :eval_string_source
      return eval_block_frame_shape?(frames) unless code_location

      tree = begin
        RubyVM::AbstractSyntaxTree.of(method)
      rescue StandardError
        nil
      end
      if tree && tree.type == :SCOPE &&
          [tree.first_lineno, tree.first_column, tree.last_lineno, tree.last_column] == code_location
        return false unless eval_block_frame_shape?(frames)
        return eval_live_proc_declares?(method, frames) != true
      end

      eval_block_frame_shape?(frames)
    rescue StandardError
      true
    end

    def eval_live_proc_declares?(method, frames)
      return false unless defined?(RubyVM::InstructionSequence)

      index = frames.index { |location| EVAL_FRAME_LABELS.include?(location.base_label) }
      return false unless index && index.positive?

      frame = frames[index - 1]
      target = begin
        RubyVM::InstructionSequence.of(method)
      rescue StandardError
        nil
      end
      return false unless target

      matched_frame = false
      matched_sequences = []
      ObjectSpace.each_object(Proc) do |proc|
        begin
          sequence = RubyVM::InstructionSequence.of(proc)
          next unless sequence
          next unless sequence.label == frame.label && sequence.path == frame.path
          code_location = sequence.to_a.dig(4, :code_location)
          next unless code_location && frame.lineno.between?(code_location[0], code_location[2])

          matched_frame = true
          matched_sequences << sequence
          return true if eval_chunk_path(sequence, target)
        rescue StandardError
          next
        end
      end
      return false unless matched_frame
      return true if eval_active_helper_defines?(method, frames, index, matched_sequences)
      return :eval_string_source if eval_string_literal_declares?(matched_sequences, method)

      false
    rescue StandardError
      false
    end

    def eval_string_literal_declares?(sequences, method)
      name = method.name.to_s
      sequences.any? do |sequence|
        iseq_eval_string_literals(sequence).any? { |source| eval_literal_declares_singleton?(source, name) }
      end
    rescue StandardError
      false
    end

    def iseq_eval_string_literals(sequence)
      strings = []
      recent = []
      sequence.to_a[13].each do |instruction|
        if instruction.is_a?(Integer)
          recent.clear
          next
        end
        next unless instruction.is_a?(Array)

        opcode = instruction[0]
        if %i[putstring putobject].include?(opcode)
          value = instruction[1]
          recent << value if value.is_a?(String) || value.is_a?(Symbol)
          recent.shift if recent.length > 12
          next
        end
        if opcode.is_a?(Symbol) && opcode.to_s.include?("send")
          if opcode == :opt_send_without_block
            callinfo = instruction[1]
            if callinfo.is_a?(Hash)
              mid = callinfo[:mid]
              if %i[class_eval module_eval instance_eval eval].include?(mid)
                strings.concat(recent.grep(String))
              elsif %i[send public_send __send__].include?(mid) &&
                  recent.any? { |value| %i[class_eval module_eval instance_eval eval].include?(value.to_sym) }
                strings.concat(recent.grep(String))
              end
            end
          end
          recent.clear
        elsif opcode == :pop || (opcode.is_a?(Symbol) && opcode.to_s.start_with?("set"))
          recent.clear
        end
      end
      sequence.each_child { |child| strings.concat(iseq_eval_string_literals(child)) }
      strings
    rescue StandardError
      []
    end

    def eval_literal_declares_singleton?(content, name)
      return false unless content.is_a?(String)

      require "ripper"
      sexp = Ripper.sexp(content)
      return false unless sexp

      sexp_declares_self_singleton?(sexp, name, false)
    rescue SyntaxError, ArgumentError, EncodingError, SystemStackError
      false
    end

    def sexp_declares_self_singleton?(node, name, singleton)
      return false unless node.is_a?(Array)
      return false if %i[class module].include?(node[0])

      if node[0] == :sclass
        return false if singleton

        inner = ripper_self_ref?(node[1])
        return true if sexp_declares_self_singleton?(node[2], name, inner)
      elsif node[0] == :defs
        return true if !singleton && node[3].is_a?(Array) && node[3][1] == name &&
          ripper_self_ref?(node[1])
      elsif node[0] == :def
        return true if singleton && node[1].is_a?(Array) && node[1][1] == name
      end
      node.any? { |child| sexp_declares_self_singleton?(child, name, singleton) }
    end

    def eval_active_helper_defines?(method, frames, eval_index, matched_sequences)
      path, line = method.source_location
      return false unless path && line

      target = begin
        RubyVM::InstructionSequence.of(method)
      rescue StandardError
        nil
      end
      return false unless target

      code_location = target.to_a.dig(4, :code_location)
      first, last = code_location ? [code_location[0], code_location[2]] : [line, line]
      frames[0...(eval_index - 1)].any? do |location|
        next false unless location.path == path && location.lineno.between?(first, last)

        eval_helper_method_declares?(location, target, frames, eval_index, matched_sequences)
      end
    rescue StandardError
      false
    end

    def eval_helper_method_declares?(location, target, frames, eval_index, matched_sequences)
      name = location.base_label
      if name && location.label == name && !name.start_with?("block ") &&
          name.match?(/\A[A-Za-z_]\w*[!?=]?\z/)
        return true if eval_named_helper_declares?(location, name, target, frames, eval_index, matched_sequences)
      end
      eval_block_helper_declares?(location, target, frames, eval_index, matched_sequences)
    rescue StandardError
      false
    end

    def eval_named_helper_declares?(location, name, target, frames, eval_index, matched_sequences)
      ObjectSpace.each_object(Module) do |mod|
        next if mod.singleton_class?
        next unless helper_method_defined_on?(mod, name)

        unbound = begin
          mod.instance_method(name)
        rescue NameError
          next
        end
        source = unbound.source_location
        next unless source && source[0] == location.path

        names = helper_call_names(mod, unbound, name, location.path)
        next unless eval_active_caller_calls_method?(location, frames, eval_index, names, matched_sequences)

        sequence = instruction_sequence_of(unbound)
        return true if sequence && eval_chunk_path(sequence, target)
      end
      false
    end

    # define_method and define_singleton_method helpers execute as block iseqs
    # whose caller label does not include the helper's method name. Match the
    # executing frame back to an own method on a module whose iseq has the same
    # label, path and line span, then require an active call to that method.
    def eval_block_helper_declares?(location, target, frames, eval_index, matched_sequences)
      block_label = location.label.start_with?("block ")
      return false unless block_label || location.label != location.base_label

      ObjectSpace.each_object(Module) do |mod|
        next if mod.singleton_class?

        module_own_method_names(mod).each do |method_name|
          unbound = begin
            mod.instance_method(method_name)
          rescue NameError
            next
          end
          source = unbound.source_location
          next unless source && source[0] == location.path

          sequence = instruction_sequence_of(unbound)
          next unless sequence && sequence.label == location.label && sequence.path == location.path
          code_location = sequence.to_a.dig(4, :code_location)
          next unless code_location && location.lineno.between?(code_location[0], code_location[2])

          names = helper_call_names(mod, unbound, method_name, location.path)
          next unless eval_active_caller_calls_method?(location, frames, eval_index, names, matched_sequences)
          return true if eval_chunk_path(sequence, target)
        end
      end
      false
    rescue StandardError
      false
    end

    def instruction_sequence_of(method)
      RubyVM::InstructionSequence.of(method)
    rescue StandardError
      nil
    end

    def module_own_method_names(mod)
      (mod.instance_methods(false) + mod.private_instance_methods(false) +
        mod.protected_instance_methods(false)).uniq
    rescue StandardError
      []
    end

    def helper_call_names(mod, unbound, name, path)
      names = [name.to_sym]
      names << unbound.name if unbound.respond_to?(:name) && unbound.name
      if unbound.respond_to?(:original_name) && unbound.original_name
        names << unbound.original_name
      end
      module_own_method_names(mod).each do |candidate|
        next if names.include?(candidate)

        other = begin
          mod.instance_method(candidate)
        rescue NameError
          next
        end
        next unless other == unbound

        source = other.source_location
        names << candidate if source && source[0] == path
      end
      names.uniq
    rescue StandardError
      names || []
    end

    # A helper is only accepted when the caller frame before the eval call
    # invokes it, or an active method frame between the helper and the eval
    # call does. A method defined by the eval string itself has neither.
    def eval_active_caller_calls_method?(location, frames, eval_index, symbols, matched_sequences)
      symbols = Array(symbols).uniq
      caller_frame = frames[eval_index - 1]
      if caller_frame
        return true if matched_sequences.any? do |sequence|
          symbols.any? { |symbol| iseq_calls_method?(sequence, symbol, caller_frame.lineno) }
        end
      end

      frames[0...(eval_index - 1)].any? do |frame|
        next false if frame.equal?(location)

        name = frame.base_label
        next false unless name && frame.label == name
        next false if name.start_with?("block ")
        next false unless name.match?(/\A[A-Za-z_]\w*[!?=]?\z/)

        symbols.any? { |symbol| eval_frame_method_calls?(frame, name, symbol) }
      end
    rescue StandardError
      false
    end

    def eval_frame_method_calls?(frame, name, symbol)
      ObjectSpace.each_object(Module) do |mod|
        next if mod.singleton_class?
        next unless helper_method_defined_on?(mod, name)

        unbound = begin
          mod.instance_method(name)
        rescue NameError
          next
        end
        source = unbound.source_location
        next unless source && source[0] == frame.path

        sequence = instruction_sequence_of(unbound)
        next unless sequence

        code_location = sequence.to_a.dig(4, :code_location)
        next unless code_location && frame.lineno.between?(code_location[0], code_location[2])
        return true if iseq_calls_method?(sequence, symbol, frame.lineno)
      end
      false
    rescue StandardError
      false
    end

    def iseq_calls_method?(sequence, symbol, line = nil)
      current_line = nil
      recent = []
      pending_method = nil
      found = sequence.to_a[13].any? do |instruction|
        if instruction.is_a?(Integer)
          if current_line != instruction
            pending_method = nil
            current_line = instruction
          end
          recent.clear
          next false
        end
        next false unless instruction.is_a?(Array)
        next false if line && current_line != line

        opcode = instruction[0]
        if %i[putobject putstring].include?(opcode)
          pending_method = nil
          value = instruction[1]
          if value.is_a?(Symbol) || value.is_a?(String)
            recent << value
            recent.shift if recent.length > 8
          end
          next false
        end
        next false unless opcode.is_a?(Symbol) && opcode.to_s.include?("send")

        callinfo = instruction[1]
        next false unless callinfo.is_a?(Hash)

        mid = callinfo[:mid]
        if mid == symbol
          recent.clear
          break true
        end
        if %i[send public_send __send__].include?(mid)
          sent = recent.first
          recent.clear
          pending_method = nil
          break true if sent && sent.to_s == symbol.to_s
        elsif %i[method public_method].include?(mid)
          pending_method = recent.first
          recent.clear
        elsif mid == :call
          recent.clear
          break true if pending_method && pending_method.to_s == symbol.to_s
          pending_method = nil
        else
          recent.clear
          pending_method = nil
        end
        false
      end
      return true if found

      sequence.each_child do |child|
        return true if iseq_calls_method?(child, symbol, line)
      end
      false
    rescue StandardError
      false
    end

    def helper_method_defined_on?(mod, name)
      symbol = name.to_sym
      mod.method_defined?(symbol, false) ||
        mod.private_method_defined?(symbol, false) ||
        mod.protected_method_defined?(symbol, false)
    rescue StandardError
      false
    end

    def eval_chunk_path(sequence, target)
      return [] if sequence.equal?(target)

      sequence.each_child do |child|
        path = eval_chunk_path(child, target)
        return [[child.label, child.to_a[9], child.first_lineno]] + path if path
      end
      nil
    rescue StandardError
      nil
    end

    def eval_block_frame_shape?(frames)
      index = frames.index { |location| EVAL_FRAME_LABELS.include?(location.base_label) }
      return true unless index && index.positive? && index + 1 < frames.length

      label = frames[index - 1].label
      frames[(index + 1)..].any? { |location| location.label == label }
    end

    def eval_compiled_method?(method)
      return false unless defined?(RubyVM::InstructionSequence)

      sequence = RubyVM::InstructionSequence.of(method)
      !sequence.nil? && sequence.absolute_path.nil?
    rescue ArgumentError, TypeError
      false
    end

    def singleton_def_at?(location, name)
      path, line = location
      return false unless path && line && File.file?(path)

      require "ripper"
      source = read_source(path)
      return false unless source

      sexp = Ripper.sexp(source)
      return false unless sexp

      candidates = []
      collect_ripper_callables(sexp, name.to_s, line, { singleton: false, owner: nil }, candidates)
      candidates.any? { |candidate| candidate[:singleton] }
    rescue Errno::ENOENT, SyntaxError, SystemCallError, ArgumentError, EncodingError
      false
    end

    def module_function_owner?(method)
      return false unless method.owner.is_a?(Module) && method.owner.singleton_class?

      owner = method.owner.attached_object
      owner.is_a?(Module) && !owner.is_a?(Class)
    rescue TypeError
      false
    end

    def read_source(path)
      encoding = source_encoding(path)
      return nil unless encoding && encoding.ascii_compatible?

      source = File.read(path, encoding: encoding)
      return nil unless source.valid_encoding?
      return nil if source.include?("\0")

      source
    rescue ArgumentError, EncodingError, Errno::ENOENT
      nil
    end

    def source_encoding(path)
      first = nil
      second = nil
      File.open(path, "rb") do |file|
        first = file.gets
        second = file.gets
      end
      line = first&.start_with?("#!".b) ? second : first
      return Encoding.default_external unless line

      raw = line.b
      name = raw[/\b(?:en)?coding\s*[:=]\s*([A-Za-z0-9._-]+)/in, 1]
      if name.nil? && raw.match?(/\bvim?:/i) && raw.include?("set".b)
        name = raw[/fileencoding\s*=\s*([A-Za-z0-9._-]+)/in, 1]
      end
      return Encoding.default_external unless name

      Encoding.find(name)
    rescue ArgumentError, Errno::ENOENT
      nil
    end

    def ripper_defaults(path, method)
      require "ripper"
      source = read_source(path)
      return unless source

      sexp = Ripper.sexp(source)
      callable = find_ripper_callable(sexp, method)
      return unless callable

      found = {}
      Array(callable[2]).each do |parameter|
        found[parameter[0][1].to_sym] = ripper_literal(parameter[1], source, parameter[0])
      end
      Array(callable[5]).each do |parameter|
        label = parameter[0]
        next unless label.is_a?(Array) && parameter[1]

        found[label[1].to_s.delete_suffix(":").to_sym] = ripper_literal(parameter[1], source, label)
      end
      found
    end

    def find_ripper_callable(sexp, method)
      path, line = method.source_location
      return unless path && line

      candidates = []
      collect_ripper_callables(sexp, method.original_name.to_s, line, { singleton: false, owner: nil }, candidates)
      singleton_owner = method.owner.is_a?(Module) && method.owner.singleton_class?
      matches = candidates.select { |candidate| candidate[:singleton] == singleton_owner }
      if matches.empty? && module_function_owner?(method)
        matches = candidates.reject { |candidate| candidate[:singleton] }
      end
      owner_name = definition_owner_name(method)
      if owner_name
        named = matches.select { |candidate| owner_matches?(candidate[:owner], owner_name) }
        matches = named unless named.empty?
      end
      matches.first[:params] if matches.length == 1
    end

    def collect_ripper_callables(node, name, line, scope, candidates, self_receiver_only = false)
      return unless node.is_a?(Array)

      if node[0] == :sclass
        collect_ripper_callables(node[1], name, line, scope, candidates) unless self_receiver_only
        if !self_receiver_only || ripper_self_ref?(node[1])
          collect_ripper_callables(node[2], name, line, scope.merge(singleton: true), candidates, self_receiver_only)
        end
        return
      end

      if node[0] == :class || node[0] == :module
        return if self_receiver_only

        nested = scope.merge(owner: nested_owner_name(scope[:owner], ripper_const_name(node[1])), singleton: false)
        node.drop(1).each do |child|
          collect_ripper_callables(child, name, line, nested, candidates, self_receiver_only)
        end
        return
      end

      if node[0] == :def && node[1].is_a?(Array) && node[1][1] == name && (line.nil? || node[1][2]&.first == line)
        params = ripper_params(node[2])
        if params || self_receiver_only
          candidates << { singleton: scope[:singleton], owner: scope[:owner], params: params }
        end
      elsif node[0] == :defs && node[3].is_a?(Array) && node[3][1] == name && (line.nil? || node[3][2]&.first == line)
        params = ripper_params(node[4])
        singleton = !self_receiver_only || ripper_self_ref?(node[1])
        if params || self_receiver_only
          candidates << { singleton: singleton, owner: scope[:owner], params: params }
        end
      end

      return if self_receiver_only && (node[0] == :def || node[0] == :defs)

      node.each { |child| collect_ripper_callables(child, name, line, scope, candidates, self_receiver_only) }
    end

    def ripper_self_ref?(node)
      node.is_a?(Array) && node[0] == :var_ref && node[1].is_a?(Array) &&
        node[1][0] == :@kw && node[1][1] == "self"
    end

    def nested_owner_name(parent, local)
      return parent unless local
      return local.delete_prefix("::") if local.include?("::") || parent.nil?

      "#{parent}::#{local}"
    end

    def ripper_const_name(node)
      return unless node.is_a?(Array)

      case node[0]
      when :var_ref, :const_ref, :top_const_ref, :const_path_ref
        if node[0] == :const_path_ref
          [ripper_const_name(node[1]), ripper_const_name(node[2])].compact.join("::")
        else
          ripper_const_name(node[1])
        end
      when :@const
        node[1]
      end
    end

    def definition_owner_name(method)
      owner = method.owner
      object = owner.is_a?(Module) && owner.singleton_class? ? owner.attached_object : owner
      object.name if object.is_a?(Module)
    rescue TypeError
      nil
    end

    def owner_matches?(candidate, owner_name)
      candidate == owner_name || owner_name.end_with?("::#{candidate}") || candidate&.end_with?("::#{owner_name}")
    end

    def ripper_params(node)
      return node if node.is_a?(Array) && node[0] == :params
      return node[1] if node.is_a?(Array) && node[0] == :paren

      nil
    end

    def ripper_literal(node, source, anchor)
      return NOT_LITERAL unless node.is_a?(Array)
      return NOT_LITERAL if rejected_default_form?(source, anchor)

      case node[0]
      when :@int
        Integer(node[1])
      when :var_ref
        ripper_keyword(node[1])
      when :@kw
        ripper_keyword(node)
      when :unary
        ripper_unary_integer(node)
      when :symbol_literal
        ripper_bare_symbol(node[1])
      when :dyna_symbol
        ripper_quoted_symbol(node, source, anchor)
      when :string_literal
        ripper_string(node, source, anchor)
      when :array
        node[1].nil? || node[1] == [] ? EMPTY_ARRAY : NOT_LITERAL
      when :hash
        node[1].nil? ? EMPTY_HASH : NOT_LITERAL
      else
        NOT_LITERAL
      end
    end

    def ripper_keyword(node)
      return NOT_LITERAL unless node.is_a?(Array) && node[0] == :@kw

      case node[1]
      when "nil" then nil
      when "true" then true
      when "false" then false
      else NOT_LITERAL
      end
    end

    def ripper_unary_integer(node)
      return NOT_LITERAL unless node[2].is_a?(Array) && node[2][0] == :@int

      value = Integer(node[2][1])
      case node[1]
      when :-@ then -value
      when :+@ then value
      else NOT_LITERAL
      end
    end

    def ripper_bare_symbol(node)
      return NOT_LITERAL unless node.is_a?(Array) && node[0] == :symbol

      ident = node[1]
      return NOT_LITERAL unless ident.is_a?(Array) && [:@ident, :@const, :@op, :@kw, :@gvar, :@ivar, :@cvar].include?(ident[0])

      ident[1].to_sym
    end

    def ripper_quoted_symbol(node, source, anchor)
      return NOT_LITERAL unless ripper_plain_string?(node[1])

      text = ripper_string_value(node[1], source, anchor, symbol: true)
      text.equal?(NOT_LITERAL) ? NOT_LITERAL : text.to_sym
    end

    def ripper_string(node, source, anchor)
      return NOT_LITERAL unless ripper_plain_string?(node[1])
      return NOT_LITERAL if ripper_heredoc?(node, source, anchor)

      ripper_string_value(node[1], source, anchor, symbol: false)
    end

    def ripper_heredoc?(_node, source, anchor)
      index = ripper_default_index(source, anchor)
      index && source.b.byteslice(index, 2) == "<<"
    end

    def rejected_default_form?(source, anchor)
      index = ripper_default_index(source, anchor)
      return false unless index

      raw = source.b
      prefix = raw.byteslice(index, 2)
      raw.getbyte(index) == 63 || (prefix && prefix.getbyte(0) == 37 && "%wWiIxrs".include?(prefix[1]))
    end

    def ripper_string_value(content, source, anchor, symbol:)
      index = ripper_default_index(source, anchor)
      return NOT_LITERAL unless index

      index += 1 if symbol && source.b.getbyte(index) == 58
      slice = scan_quoted(source.b, index)
      return NOT_LITERAL unless slice

      value = eval(slice.force_encoding(source.encoding))
      value.is_a?(String) ? value.freeze : NOT_LITERAL
    rescue SyntaxError
      NOT_LITERAL
    end

    def ripper_default_index(source, anchor)
      raw = source.b
      line_no, column = anchor[2]
      line_start = 0
      (line_no - 1).times do
        newline = raw.index("\n".b, line_start)
        return unless newline

        line_start = newline + 1
      end
      index = line_start + column + anchor[1].to_s.b.bytesize
      index = skip_default_gap(raw, index)
      if raw.getbyte(index) == 61
        index = skip_default_gap(raw, index + 1)
      end
      index
    end

    def skip_default_gap(raw, index)
      loop do
        while index < raw.bytesize && raw.getbyte(index) && whitespace_byte?(raw.getbyte(index))
          index += 1
        end
        break unless raw.getbyte(index) == 35

        newline = raw.index("\n".b, index)
        break unless newline

        index = newline + 1
      end
      index
    end

    def whitespace_byte?(byte)
      byte == 32 || byte == 9 || byte == 10 || byte == 13
    end

    def ripper_content_position(node)
      return unless node.is_a?(Array)

      node.drop(1).each do |part|
        return part[2] if part.is_a?(Array) && part[0] == :@tstring_content
      end
      nil
    end

    def scan_quoted(source, index)
      return if index >= source.length

      if source[index] == "'" || source[index] == '"'
        return scan_delimited(source, index, source[index], source[index])
      end
      if source[index, 2] == "%q" || source[index, 2] == "%Q"
        opener = source[index + 2]
        return unless opener

        closer = { "(" => ")", "[" => "]", "{" => "}", "<" => ">" }[opener] || opener
        slice = scan_delimited(source, index + 2, opener, closer)
        return unless slice

        return source[index, 2] + slice
      end
      if source[index] == "%"
        opener = source[index + 1]
        return unless opener

        closer = { "(" => ")", "[" => "]", "{" => "}", "<" => ">" }[opener]
        return unless closer

        slice = scan_delimited(source, index + 1, opener, closer)
        return unless slice

        return "%" + slice
      end
      nil
    end

    def scan_delimited(source, index, opener, closer)
      return unless source[index] == opener

      cursor = index + 1
      depth = 1
      while cursor < source.length
        char = source[cursor]
        if char == "\\"
          cursor += 2
          next
        end
        if opener != closer && char == opener
          depth += 1
        elsif char == closer
          depth -= 1
          return source[index..cursor] if depth.zero?
        end
        cursor += 1
      end
      nil
    end

    def ripper_plain_string?(node)
      return true if node.nil?
      return false unless node.is_a?(Array) && node[0] == :string_content

      node.drop(1).all? { |part| part.is_a?(Array) && part[0] == :@tstring_content }
    end
  end
end
