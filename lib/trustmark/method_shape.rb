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

    def declared_singleton_method?(method)
      frames = caller_locations(1, 64) || []
      return false if frames.any? { |location| location.base_label == "define_singleton_method" }

      name = method.original_name
      return true if singleton_def_at?(method.source_location, name)
      return true if frames.any? { |location| singleton_def_at?([location.path, location.lineno], name) }

      eval_frames = frames.select { |location| EVAL_FRAME_LABELS.include?(location.base_label) }
      unless eval_frames.empty?
        heredoc = eval_frames.any? do |eval_frame|
          frames.any? do |location|
            location.path == eval_frame.path && singleton_def_in_heredoc?(location.path, location.lineno, name)
          end
        end
        return true if heredoc

        return eval_declared_singleton_method?(method, frames)
      end

      path = method.source_location&.first
      return false if path && File.file?(path)

      frames.none? { |location| File.file?(location.path) && !location.path.include?("/lib/trustmark/") }
    end

    EVAL_FRAME_LABELS = %w[class_eval module_eval].freeze
    GENERATED_SINGLETON_FRAME_LABELS = %w[
      define_singleton_method define_method attr_reader attr_writer attr_accessor
    ].freeze

    def eval_declared_singleton_method?(method, frames)
      path, line = method.source_location
      return false unless path && line

      name = method.original_name
      unless File.file?(path)
        eval_call = frames.find { |location| EVAL_FRAME_LABELS.include?(location.base_label) }
        return false unless eval_call && eval_call.path == path
        return false if frames.any? { |location| GENERATED_SINGLETON_FRAME_LABELS.include?(location.base_label) }

        return frames.any? do |location|
          location.path == path && location.lineno == line && !EVAL_FRAME_LABELS.include?(location.base_label)
        end
      end

      in_heredoc = singleton_def_in_heredoc?(path, line, name)
      return in_heredoc unless in_heredoc.nil?

      return false if frames.any? { |location| GENERATED_SINGLETON_FRAME_LABELS.include?(location.base_label) }
      return eval_string_declaration?(path, line, frames) if eval_compiled_method?(method)
      return false if literal_callable_at?(path, line, name)

      declaration = frames.find { |location| location.path == path && location.lineno == line }
      return false unless declaration
      return false if EVAL_FRAME_LABELS.include?(declaration.base_label)

      true
    end

    def eval_string_declaration?(path, line, frames)
      frames.any? do |location|
        location.path == path && location.lineno == line && !EVAL_FRAME_LABELS.include?(location.base_label)
      end
    end

    def eval_compiled_method?(method)
      return false unless defined?(RubyVM::InstructionSequence)

      sequence = RubyVM::InstructionSequence.of(method)
      !sequence.nil? && sequence.absolute_path.nil?
    rescue ArgumentError, TypeError
      false
    end

    def singleton_def_in_heredoc?(path, line, name)
      return nil unless path && line && File.file?(path)

      require "ripper"
      source = read_source(path)
      return false unless source

      range = heredoc_content_range(source, line)
      return nil unless range

      start_line, end_line = range
      content = source.lines[(start_line - 1)...(end_line - 1)].to_a.join
      sexp = Ripper.sexp(content)
      return false unless sexp

      candidates = []
      collect_ripper_callables(sexp, name.to_s, line - start_line + 1, { singleton: false, owner: nil }, candidates)
      candidates.any? { |candidate| candidate[:singleton] }
    rescue Errno::ENOENT, SyntaxError, SystemCallError, ArgumentError, EncodingError
      false
    end

    def heredoc_content_range(source, line)
      require "ripper"
      pending = []
      Ripper.lex(source).each do |(position, event, _token, _state)|
        case event
        when :on_heredoc_beg
          entry = { start: pending.empty? ? position[0] + 1 : nil, end: nil }
          pending << entry
        when :on_heredoc_end
          entry = pending.shift
          next unless entry
          entry[:end] = position[0]
          pending.first[:start] = position[0] + 1 if pending.first && pending.first[:start].nil?
          return [entry[:start], entry[:end]] if entry[:start] && line >= entry[:start] && line < entry[:end]
        end
      end
      nil
    end

    def literal_callable_at?(path, line, name)
      return false unless path && line && File.file?(path)

      require "ripper"
      source = read_source(path)
      return true unless source

      sexp = Ripper.sexp(source)
      return true unless sexp

      candidates = []
      collect_ripper_callables(sexp, name.to_s, line, { singleton: false, owner: nil }, candidates)
      !candidates.empty?
    rescue Errno::ENOENT, SyntaxError, SystemCallError, ArgumentError, EncodingError
      true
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
      return nil unless encoding.ascii_compatible?

      File.read(path, encoding: encoding)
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
      Encoding.default_external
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

    def collect_ripper_callables(node, name, line, scope, candidates)
      return unless node.is_a?(Array)

      if node[0] == :sclass
        collect_ripper_callables(node[1], name, line, scope, candidates)
        collect_ripper_callables(node[2], name, line, scope.merge(singleton: true), candidates)
        return
      end

      if node[0] == :class || node[0] == :module
        nested = scope.merge(owner: nested_owner_name(scope[:owner], ripper_const_name(node[1])), singleton: false)
        node.drop(1).each { |child| collect_ripper_callables(child, name, line, nested, candidates) }
        return
      end

      if node[0] == :def && node[1].is_a?(Array) && node[1][1] == name && node[1][2]&.first == line
        params = ripper_params(node[2])
        candidates << { singleton: scope[:singleton], owner: scope[:owner], params: params } if params
      elsif node[0] == :defs && node[3].is_a?(Array) && node[3][1] == name && node[3][2]&.first == line
        params = ripper_params(node[4])
        candidates << { singleton: true, owner: scope[:owner], params: params } if params
      end

      node.each { |child| collect_ripper_callables(child, name, line, scope, candidates) }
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
