# frozen_string_literal: true

module Trustmark
  # Recovers literal default values for optional parameters. Literal-ness is
  # decided from syntax nodes, not from the default's source text. The
  # classifier returns a Ruby value: a frozen literal, or a marker that the
  # wrapper replaces with a fresh [] or {} on each call. The full gem uses
  # Prism. Runtime-only mode uses Ripper, which is part of the standard
  # library, so the runtime gem stays dependency-free.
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

      found = defined?(Prism) ? prism_defaults(path, line, method.name) : ripper_defaults(path, line, method.name)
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
      frozen = false
      File.foreach(path) do |line|
        text = line.sub(/\A\uFEFF/, "")
        next if text.start_with?("#!")

        stripped = text.strip
        next if stripped.empty?

        unless stripped.start_with?("#")
          break
        end
        if stripped.match?(/\A#\s*frozen_string_literal:\s*true\b/)
          frozen = true
        elsif stripped.match?(/\A#\s*frozen_string_literal:\s*false\b/)
          frozen = false
        end
      end
      frozen
    rescue Errno::ENOENT
      false
    end

    def prism_defaults(path, line, name)
      node = find_prism_callable(Prism.parse_file(path).value, name, line)
      return unless node&.parameters
      unless node.is_a?(Prism::DefNode) && node.parameters.is_a?(Prism::ParametersNode)
        raise DeclarationError, "Trustmark supports literal default values only"
      end

      found = {}
      node.parameters.optionals.each do |parameter|
        found[parameter.name] = prism_literal(parameter.value)
      end
      node.parameters.keywords.each do |parameter|
        next unless parameter.is_a?(Prism::OptionalKeywordParameterNode)

        found[parameter.name] = prism_literal(parameter.value)
      end
      found
    end

    def find_prism_callable(node, name, line)
      return unless node
      if node.is_a?(Prism::DefNode) && node.name == name && node.location.start_line == line
        return node
      end
      if node.is_a?(Prism::BlockNode) && node.location.start_line == line && node.parameters
        return node
      end
      if node.is_a?(Prism::LambdaNode) && node.location.start_line == line && node.parameters
        return node
      end

      node.compact_child_nodes.each do |child|
        found = find_prism_callable(child, name, line)
        return found if found
      end
      nil
    end

    def prism_literal(node)
      case node
      when Prism::IntegerNode
        node.value
      when Prism::StringNode
        node.heredoc? || node.opening == "?" ? NOT_LITERAL : node.unescaped.dup.freeze
      when Prism::SymbolNode
        node.opening.to_s.start_with?("%s") ? NOT_LITERAL : node.unescaped.to_sym
      when Prism::NilNode
        nil
      when Prism::TrueNode
        true
      when Prism::FalseNode
        false
      when Prism::ArrayNode
        node.elements.empty? ? EMPTY_ARRAY : NOT_LITERAL
      when Prism::HashNode
        node.elements.empty? ? EMPTY_HASH : NOT_LITERAL
      else
        NOT_LITERAL
      end
    end

    def ripper_defaults(path, line, name)
      require "ripper"
      source = File.read(path)
      sexp = Ripper.sexp(source)
      callable = find_ripper_callable(sexp, name.to_s, line)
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

    def find_ripper_callable(node, name, line)
      return unless node.is_a?(Array)
      if node[0] == :def && node[1].is_a?(Array) && node[1][1] == name && node[1][2]&.first == line
        return ripper_params(node[2])
      end
      if node[0] == :defs && node[3].is_a?(Array) && node[3][1] == name && node[3][2]&.first == line
        return ripper_params(node[4])
      end

      node.each do |child|
        found = find_ripper_callable(child, name, line)
        return found if found
      end
      nil
    end

    def ripper_params(node)
      return node if node.is_a?(Array) && node[0] == :params
      return node[1] if node.is_a?(Array) && node[0] == :paren

      nil
    end

    def ripper_literal(node, source, anchor)
      return NOT_LITERAL unless node.is_a?(Array)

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

    def ripper_heredoc?(node, source, anchor)
      position = ripper_content_position(node[1])
      return true if position && position[0] != anchor[2][0]

      index = ripper_default_index(source, anchor)
      index && source.b.byteslice(index, 2) == "<<"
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
      index += 1 while index < raw.bytesize && raw.getbyte(index) && whitespace_byte?(raw.getbyte(index))
      if raw.getbyte(index) == 61
        index += 1
        index += 1 while index < raw.bytesize && raw.getbyte(index) && whitespace_byte?(raw.getbyte(index))
      end
      index
    end

    def whitespace_byte?(byte)
      byte == 32 || byte == 9 || byte == 13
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
        elsif char == "\n" && opener == closer
          return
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
