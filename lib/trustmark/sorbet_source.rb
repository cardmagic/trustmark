# frozen_string_literal: true

require "prism"

module Trustmark
  # Source inspection for Sorbet signatures. This lives in the full gem because
  # it needs Prism. The runtime gem recovers signed parameters from the original
  # method and checks the resolved signature on the first call.
  module SorbetSource
    module_function

    def reject_unpreservable_sig!(sig_proc)
      path, = sig_proc.source_location
      unless path && File.file?(path)
        raise DeclarationError, "Trustmark supports only a plain params/returns Sorbet sig"
      end

      names = sig_call_names(sig_proc)
      # A signature declared inside an eval string still reports this file as
      # its source location, but has no literal sig call there. Accept it at
      # declaration time and let the resolved signature check reject unsupported
      # modes, matching runtime-only behavior.
      return if names.nil?

      forbidden = [:void, :abstract, :override, :overridable]
      return if (names & forbidden).empty? && names.any?

      raise DeclarationError, "Trustmark supports only a plain params/returns Sorbet sig"
    end

    def reject_later_modifiers!(owner, name, sig_proc)
      path, line = sig_proc.source_location
      return unless path && File.file?(path)

      root = parsed_source(path).value
      scope = enclosing_scope(root, line)
      return unless later_modifier?(scope, name, line)

      raise DeclarationError, "Trustmark supports only a plain params/returns Sorbet sig"
    end

    def source_parameters(name, source)
      path, line = source.source_location
      return unless path && File.file?(path)

      node = find_def_after(parsed_source(path).value, name, line)
      return unless node&.parameters

      # Match Method#parameters order so supported shapes validate and wrapper
      # argument lists always follow Ruby's own binding order.
      parameters = []
      node.parameters.requireds.each { |parameter| parameters << parameter_entry(parameter, :req) }
      node.parameters.optionals.each { |parameter| parameters << parameter_entry(parameter, :opt) }
      parameters << parameter_entry(node.parameters.rest, :rest) if node.parameters.rest
      node.parameters.posts.each { |parameter| parameters << parameter_entry(parameter, :req) }
      node.parameters.keywords.each do |parameter|
        kind = parameter.is_a?(Prism::OptionalKeywordParameterNode) ? :key : :keyreq
        parameters << parameter_entry(parameter, kind)
      end
      parameters << parameter_entry(node.parameters.keyword_rest, :keyrest) if node.parameters.keyword_rest
      parameters << parameter_entry(node.parameters.block, :block) if node.parameters.block
      parameters
    end

    def parameter_entry(parameter, kind)
      return [kind, parameter.name] if parameter.respond_to?(:name)

      # Destructured targets, argument forwarding, and `**nil` are Prism node
      # types without a `name`; return shapes that the runtime rejects with its
      # documented required-positional-parameters error instead of raising
      # NoMethodError.
      case parameter
      when Prism::MultiTargetNode then [:destructure, nil]
      when Prism::ForwardingParameterNode then [:forward_args, nil]
      when Prism::NoKeywordsParameterNode then [:no_keywords, nil]
      else [:unsupported, nil]
      end
    end

    def sig_call_names(sig_proc)
      path, line = sig_proc.source_location
      return unless path && File.file?(path)

      block = find_sig_block(parsed_source(path).value, line)
      return unless block

      body = block.body
      statements = body.is_a?(Prism::StatementsNode) ? body.body : [body].compact
      statements.flat_map { |statement| sig_call_chain_names(statement) }
    end

    # Only the outer chain of sig DSL calls matters (`params(...).returns(...)`).
    # Calls inside type expressions (for example `T.proc.void`) are type data,
    # not signature modifiers.
    def sig_call_chain_names(node)
      names = []
      while node.is_a?(Prism::CallNode)
        names << node.name
        node = node.receiver
      end
      names
    end

    def enclosing_scope(root, line)
      containing_scopes(root, line).reverse.find { |scope| scope_node?(scope) } || root
    end

    def later_modifier?(node, name, line)
      return false unless node
      if node.is_a?(Prism::CallNode) && [:abstract, :override, :overridable].include?(node.name) && node.location.start_line >= line
        argument = node.arguments&.arguments&.first
        return true if argument.is_a?(Prism::SymbolNode) && argument.unescaped.to_sym == name
      end
      node.compact_child_nodes.any? do |child|
        next false if scope_node?(child) || child.is_a?(Prism::DefNode) || child.is_a?(Prism::BlockNode)

        later_modifier?(child, name, line)
      end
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

    # Search the source bodies that actually enclose the signature line, from
    # innermost to outermost. The first `def` after the signature with the
    # matching name must come from the same class/module body: later classes or
    # nested classes with the same method name are separate definitions.
    def find_def_after(root, name, line)
      containing_scopes(root, line).reverse_each do |scope|
        found = find_def_in_body(scope, name, line)
        return found if found
      end
      find_def_in_body(root, name, line)
    end

    def containing_scopes(node, line)
      return [] unless node
      return [] unless node.location.start_line <= line && line <= node.location.end_line

      scopes = []
      scopes << node if scope_node?(node) || node.is_a?(Prism::BlockNode)
      node.compact_child_nodes.each do |child|
        scopes.concat(containing_scopes(child, line))
      end
      scopes
    end

    def scope_node?(node)
      node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode) || node.is_a?(Prism::SingletonClassNode)
    end

    def find_def_in_body(node, name, line)
      return unless node
      if node.is_a?(Prism::DefNode)
        return node if node.name == name && node.location.start_line >= line
        return nil
      end
      node.compact_child_nodes.each do |child|
        next if scope_node?(child)
        next if foreign_block_call?(child)

        found = find_def_in_body(child, name, line)
        return found if found
      end
      nil
    end

    # Calls with an explicit receiver or constructor calls execute their blocks
    # in another class/module body (class_eval, module_eval, Class.new, and
    # similar). Definitions inside those blocks belong to that body, not to the
    # class body being searched.
    def foreign_block_call?(node)
      return false unless node.is_a?(Prism::CallNode) && node.block

      return true if node.name == :new
      return true unless node.receiver.nil? || node.receiver.is_a?(Prism::SelfNode)

      false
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