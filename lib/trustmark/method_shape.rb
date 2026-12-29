# frozen_string_literal: true

module Trustmark
  # Recovers literal default values for optional parameters. Literal-ness is
  # decided from syntax nodes, not from the default's source text. The full gem
  # uses Prism. Runtime-only mode uses Ripper, which is part of the standard
  # library, so the runtime gem stays dependency-free.
  module MethodShape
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
      needed.each do |kind, name|
        literal = found[name]
        unless literal
          raise DeclarationError, "Trustmark supports literal default values only"
        end
        values[name] = literal
      end
      [values, frozen_string_file?(path)]
    end

    def frozen_string_file?(path)
      File.open(path, "r") do |file|
        2.times do
          line = file.gets
          return true if line&.match?(/\A#\s*frozen_string_literal:\s*true/)
        end
      end
      false
    rescue Errno::ENOENT
      false
    end

    def prism_defaults(path, line, name)
      node = find_prism_callable(Prism.parse_file(path).value, name, line)
      return unless node&.parameters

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
      when Prism::IntegerNode, Prism::StringNode, Prism::SymbolNode,
           Prism::NilNode, Prism::TrueNode, Prism::FalseNode
        node.slice
      when Prism::ArrayNode
        node.elements.empty? ? node.slice : nil
      when Prism::HashNode
        node.elements.empty? ? node.slice : nil
      end
    end

    def ripper_defaults(path, line, name)
      require "ripper"
      sexp = Ripper.sexp(File.read(path))
      callable = find_ripper_callable(sexp, name.to_s, line)
      return unless callable

      params = callable
      found = {}
      Array(params[2]).each do |parameter|
        found[parameter[0][1].to_sym] = ripper_literal(parameter[1], path)
      end
      Array(params[5]).each do |parameter|
        label = parameter[0]
        next unless label.is_a?(Array) && parameter[1]

        found[label[1].to_s.delete_suffix(":").to_sym] = ripper_literal(parameter[1], path)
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

    def ripper_literal(node, path)
      return unless node.is_a?(Array)

      case node[0]
      when :@int, :symbol_literal, :nil, :true, :false
        ripper_source(node)
      when :@kw
        node[1] if %w[nil true false].include?(node[1])
      when :string_literal
        ripper_quoted_source(path, node) if ripper_plain_string?(node[1])
      when :symbol
        inner = node[1]
        ripper_source(node) if inner.is_a?(Array) && inner[0] == :symbol_literal
      when :unary
        ripper_source(node) if node[1] == :-@ && node[2].is_a?(Array) && node[2][0] == :@int
      when :array
        ripper_source(node) if node[1].nil? || node[1] == []
      when :hash
        ripper_source(node) if node[1].nil?
      end
    end

    def ripper_quoted_source(path, node)
      part = node[1].drop(1).find { |child| child.is_a?(Array) && child[0] == :@tstring_content }
      return node[1] == [:string_content] || node[1].drop(1).empty? ? '""' : nil unless part

      line_no, column = part[2]
      line = File.readlines(path)[line_no - 1]
      start = column
      start -= 1 while start.positive? && line[start] != '"' && line[start] != "'"
      quote = line[start]
      finish = start + 1
      while finish < line.length
        if line[finish] == "\\"
          finish += 2
          next
        end
        break if line[finish] == quote

        finish += 1
      end
      line[start..finish]
    end

    def ripper_plain_string?(node)
      return true if node.nil?
      return false unless node.is_a?(Array) && node[0] == :string_content

      node.drop(1).all? { |part| part.is_a?(Array) && part[0] == :@tstring_content }
    end

    def ripper_source(node)
      case node[0]
      when :@int, :@kw then node[1]
      when :symbol_literal then ":#{node[1][1]}"
      when :nil then "nil"
      when :true then "true"
      when :false then "false"
      when :unary then "-#{node[2][1]}"
      when :array then "[]"
      when :hash then "{}"
      when :symbol then ":#{node[1][1][1]}"
      end
    end
  end
end
