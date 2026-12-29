# frozen_string_literal: true

module Trustmark
  # Recovers literal default values for optional parameters. Method#parameters
  # reports the shape but not the default, and the runtime gem cannot depend on
  # Prism. Defaults are read from the method's source and accepted only when
  # they are literals.
  module MethodShape
    module_function

    LITERAL = /\A(?:
      -?\d[\d_]* |
      :(?:[A-Za-z_]\w*[!?=]?|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*') |
      "(?:\\.|[^"\\])*" |
      '(?:\\.|[^'\\])*' |
      nil | true | false |
      \[\] | \{\}
    )\z/x

    def defaults(method, parameters)
      needed = parameters.select { |kind, _| kind == :opt || kind == :key }
      return [{}, false] if needed.empty?

      path, line = method&.source_location
      unless path && line && File.file?(path)
        raise DeclarationError, "Trustmark cannot recover literal defaults without method source"
      end

      text = parameter_text(path, line, method.name)
      unless text
        raise DeclarationError, "Trustmark cannot recover literal defaults without method source"
      end

      found = parse_defaults(text)
      frozen = frozen_string_file?(path)
      values = {}
      needed.each do |kind, name|
        literal = found[name]
        unless literal && literal.match?(LITERAL)
          raise DeclarationError, "Trustmark supports literal default values only"
        end
        values[name] = literal
      end
      [values, frozen]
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

    def parameter_text(path, line, name)
      lines = File.readlines(path)
      window = lines[(line - 1), 12]&.join
      return unless window

      if (match = window.match(/\bdef\s+(?:self\.)?#{Regexp.escape(name.to_s)}\s*(\(|$|\n|=)/))
        return "" unless match[1] == "("

        return balanced(window, match.end(0) - 1, "(", ")")
      end

      if (match = window.match(/\|([^|]*)\|/))
        return match[1]
      end

      nil
    end

    def balanced(text, open_index, open, close)
      depth = 0
      index = open_index
      while index < text.length
        char = text[index]
        depth += 1 if char == open
        depth -= 1 if char == close
        return text[(open_index + 1)...index] if depth.zero? && char == close
        index += 1
      end
      nil
    end

    def parse_defaults(text)
      found = {}
      split_parameters(text).each do |part|
        part = part.strip
        next if part.empty? || part.start_with?("&", "*")

        if (match = part.match(/\A([A-Za-z_]\w*)\s*=\s*(.+)\z/m))
          found[match[1].to_sym] = match[2].strip
        elsif (match = part.match(/\A([A-Za-z_]\w*):\s*(.+)\z/m))
          found[match[1].to_sym] = match[2].strip
        end
      end
      found
    end

    def split_parameters(text)
      parts = []
      current = +""
      depth = 0
      quote = nil
      text.each_char do |char|
        if quote
          current << char
          quote = nil if char == quote
          next
        end
        if char == '"' || char == "'"
          quote = char
          current << char
        elsif "([{".include?(char)
          depth += 1
          current << char
        elsif ")]}".include?(char)
          depth -= 1
          current << char
        elsif char == "," && depth.zero?
          parts << current
          current = +""
        else
          current << char
        end
      end
      parts << current
      parts
    end
  end
end
