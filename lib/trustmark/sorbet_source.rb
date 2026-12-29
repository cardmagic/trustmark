# frozen_string_literal: true

require "prism"

module Trustmark
  # Source inspection for Sorbet signatures. This lives in the full gem because
  # it needs Prism. The runtime gem recovers signed parameters from the original
  # method and checks the resolved signature on the first call.
  module SorbetSource
    module_function

    def reject_unpreservable_sig!(sig_proc)
      names = sig_call_names(sig_proc)
      forbidden = [:void, :abstract, :override, :overridable]
      return if names && (names & forbidden).empty? && names.any?

      raise DeclarationError, "Trustmark supports only a plain params/returns Sorbet sig"
    end

    def reject_later_modifiers!(owner, name, sig_proc)
      path, line = sig_proc.source_location
      return unless path && File.file?(path)
      return unless later_modifier?(parsed_source(path).value, name, line)

      raise DeclarationError, "Trustmark supports only a plain params/returns Sorbet sig"
    end

    def source_parameters(name, source)
      path, line = source.source_location
      return unless path && File.file?(path)

      node = find_def_after(parsed_source(path).value, name, line)
      return unless node&.parameters

      parameters = []
      node.parameters.requireds.each { |parameter| parameters << [:req, parameter.name] }
      node.parameters.optionals.each { |parameter| parameters << [:opt, parameter.name] }
      node.parameters.keywords.each do |parameter|
        kind = parameter.is_a?(Prism::OptionalKeywordParameterNode) ? :key : :keyreq
        parameters << [kind, parameter.name]
      end
      parameters << [:rest, node.parameters.rest.name] if node.parameters.rest
      parameters << [:keyrest, node.parameters.keyword_rest.name] if node.parameters.keyword_rest
      parameters << [:block, node.parameters.block.name] if node.parameters.block
      parameters
    end

    def sig_call_names(sig_proc)
      path, line = sig_proc.source_location
      return unless path && File.file?(path)

      block = find_sig_block(parsed_source(path).value, line)
      return unless block

      names = []
      collect_calls(block.body, names)
      names
    end

    def collect_calls(node, names)
      return unless node

      names << node.name if node.is_a?(Prism::CallNode)
      node.compact_child_nodes.each { |child| collect_calls(child, names) }
    end

    def later_modifier?(node, name, line)
      return false unless node
      if node.is_a?(Prism::CallNode) && [:abstract, :override, :overridable].include?(node.name) && node.location.start_line >= line
        argument = node.arguments&.arguments&.first
        return true if argument.is_a?(Prism::SymbolNode) && argument.unescaped.to_sym == name
      end
      node.compact_child_nodes.any? { |child| later_modifier?(child, name, line) }
    end

    def find_sig_block(node, line)
      return unless node
      if node.is_a?(Prism::CallNode) && node.name == :sig && node.block && node.block.location.start_line == line
        return node.block
      end
      node.compact_child_nodes.each do |child|
        found = find_sig_block(child, line)
        return found if found
      end
      nil
    end

    def find_def_after(node, name, line)
      return unless node
      if node.is_a?(Prism::DefNode) && node.name == name && node.location.start_line >= line
        return node
      end
      node.compact_child_nodes.each do |child|
        found = find_def_after(child, name, line)
        return found if found
      end
      nil
    end

    def parsed_source(path)
      cache = Trustmark.instance_variable_get(:@trustmark_parsed_sources) || {}
      cached = cache[path]
      stamp = [File.mtime(path), File.size(path), File.read(path).hash]
      return cached[:parsed] if cached && cached[:stamp] == stamp

      parsed = ::Prism.parse_file(path)
      cache[path] = { stamp: stamp, parsed: parsed }
      Trustmark.instance_variable_set(:@trustmark_parsed_sources, cache)
      parsed
    end
  end
end
