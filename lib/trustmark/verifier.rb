# frozen_string_literal: true

require_relative "../trustmark"
require "prism"
require "open3"
require "timeout"

module Trustmark
  # Translate a deliberately tiny, typed Ruby subset to SMT-LIB; Z3 solves the
  # proof obligation. No source files are loaded, evaluated, or executed.
  module Verifier
    class Unsupported < StandardError; end
    Term = Data.define(:sort, :text)
    Obligation = Data.define(:kind, :formula)
    CompileContext = Data.define(:constants, :obligations, :counter)
    Result = Data.define(:name, :line, :status, :detail)

    OBLIGATION_MESSAGES = {
      divisor: "division/modulo requires proved positive divisor",
      clamp: "clamp requires proved min <= max"
    }.freeze

    DANGEROUS_CONSTANT_METHODS = %w[
      const_set remove_const autoload send __send__ public_send
      eval class_eval module_eval instance_eval
      to_sym intern to_proc method public_method instance_method public_instance_method
    ].freeze

    require_relative "verifier/internal_arithmetic"

    class Expressions
      extend Trustmark
      include InternalArithmetic

      def compile(node, env, context = nil)
        ctx = context || CompileContext.new(constants: {}, obligations: [], counter: [0])
        compile_node(node, env, [], ctx)
      end

      # Runtime contract: a successful sort check may neither change the term
      # nor return a term of a different sort. Rejection still raises Unsupported.
      contract do
        inputs term: Term, sort: Symbol
        returns Term
        ensures { |term, sort, result| result.equal?(term) && result.sort == sort }
      end
      def typed(term, sort)
        reject!("expected #{sort}, found #{term.sort}") unless term.sort == sort
        term
      end

      private

      def compile_node(node, env, path, context)
        case node
        when Prism::StatementsNode
          compile_statements(node.body, env, path, context)
        when Prism::ParenthesesNode
          compile_node(node.body, env, path, context)
        when Prism::IntegerNode
          integer_literal_term(node.value)
        when Prism::TrueNode then Term.new(:bool, "true")
        when Prism::FalseNode then Term.new(:bool, "false")
        when Prism::LocalVariableReadNode
          env.fetch(node.name) { reject!("unbound local #{node.name}") }
        when Prism::ConstantReadNode
          compile_constant(node.name, context)
        when Prism::AndNode, Prism::OrNode
          compile_logical(node, env, path, context)
        when Prism::CallNode
          compile_call(node, env, path, context)
        when Prism::IfNode
          compile_if(node, env, path, context)
        else
          reject!("unsupported expression #{node&.class || 'empty'}")
        end
      end

      def integer_literal_term(value)
        magnitude = integer_magnitude(value)
        Term.new(:int, value.negative? ? "(- #{magnitude})" : magnitude.to_s)
      end

      def compile_constant(name, context)
        value = context.constants.fetch(name) { reject!("unsupported constant #{name}") }
        integer_literal_term(value)
      end

      def compile_statements(nodes, env, path, context)
        reject!("expected one expression") if nodes.empty?
        return compile_node(nodes.first, env, path, context) if nodes.length == 1

        compile_let_sequence(nodes, env, path, context)
      end

      def compile_let_sequence(nodes, env, path, context)
        first = nodes.first
        reject!("expected local binding before final expression") unless first.is_a?(Prism::LocalVariableWriteNode)

        name = first.name
        reject!("cannot reassign parameter or local #{name}") if env.key?(name)

        rhs = compile_node(first.value, env, path, context)
        var = next_let_var(context)
        inner_obligations = []
        inner_context = CompileContext.new(constants: context.constants, obligations: inner_obligations, counter: context.counter)
        body = compile_statements(nodes.drop(1), env.merge(name => Term.new(rhs.sort, var)), path, inner_context)
        inner_obligations.each do |obligation|
          context.obligations << Obligation.new(obligation.kind, "(let ((#{var} #{rhs.text})) #{obligation.formula})")
        end
        Term.new(body.sort, "(let ((#{var} #{rhs.text})) #{body.text})")
      end

      def compile_logical(node, env, path, context)
        left = typed(compile_node(node.left, env, path, context), :bool)
        is_and = node.is_a?(Prism::AndNode)
        right_path = path + [is_and ? left.text : "(not #{left.text})"]
        right = typed(compile_node(node.right, env, right_path, context), :bool)
        operator = is_and ? "and" : "or"
        Term.new(:bool, "(#{operator} #{left.text} #{right.text})")
      end

      def compile_if(node, env, path, context)
        condition = typed(compile_node(node.predicate, env, path, context), :bool)
        yes = compile_node(node.statements, env, path + [condition.text], context)
        no = compile_else_branch(node.subsequent, env, path + ["(not #{condition.text})"], context)
        typed(no, yes.sort)
        Term.new(yes.sort, "(ite #{condition.text} #{yes.text} #{no.text})")
      end

      def compile_else_branch(otherwise, env, no_path, context)
        return compile_node(otherwise.statements, env, no_path, context) if otherwise.is_a?(Prism::ElseNode)
        return compile_if(otherwise, env, no_path, context) if otherwise.is_a?(Prism::IfNode)

        reject!("if requires an explicit else")
      end

      def compile_call(node, env, path, context)
        reject!("unsupported receiver/block") unless node.receiver && !node.block && !node.safe_navigation?

        receiver = compile_node(node.receiver, env, path, context)
        args = node.arguments&.arguments || []
        return compile_unary_call(node.name, receiver, context) if args.empty?
        return compile_binary_call(node.name, receiver, args.first, env, path, context) if args.length == 1
        return compile_ternary_call(node.name, receiver, args, env, path, context) if args.length == 2

        reject!("unsupported call #{node.name}")
      end

      def compile_unary_call(name, receiver, context)
        case name
        when :"!"
          Term.new(:bool, "(not #{typed(receiver, :bool).text})")
        when :"-@"
          Term.new(:int, "(- #{typed(receiver, :int).text})")
        when :zero?
          Term.new(:bool, "(= #{typed(receiver, :int).text} 0)")
        when :positive?
          Term.new(:bool, "(> #{typed(receiver, :int).text} 0)")
        when :negative?
          Term.new(:bool, "(< #{typed(receiver, :int).text} 0)")
        when :abs
          var = next_let_var(context)
          Term.new(:int, "(let ((#{var} #{typed(receiver, :int).text})) (ite (< #{var} 0) (- #{var}) #{var}))")
        else
          reject!("unsupported call #{name}")
        end
      end

      def compile_binary_call(name, receiver, arg, env, path, context)
        rhs = compile_node(arg, env, path, context)
        case name
        when :+, :-, :*
          left, right = [receiver, rhs].map { |term| typed(term, :int) }
          Term.new(:int, "(#{name} #{left.text} #{right.text})")
        when :/
          compile_division("div", receiver, rhs, path, context)
        when :%
          compile_division("mod", receiver, rhs, path, context)
        when :<, :<=, :>, :>=
          left, right = [receiver, rhs].map { |term| typed(term, :int) }
          Term.new(:bool, "(#{name} #{left.text} #{right.text})")
        when :==
          typed(rhs, receiver.sort)
          Term.new(:bool, "(= #{receiver.text} #{rhs.text})")
        when :!=
          typed(rhs, receiver.sort)
          Term.new(:bool, "(not (= #{receiver.text} #{rhs.text}))")
        else
          reject!("unsupported call #{name}")
        end
      end

      def compile_division(operator, receiver, rhs, path, context)
        left, right = [receiver, rhs].map { |term| typed(term, :int) }
        record_obligation(context, :divisor, path, "(> #{right.text} 0)")
        Term.new(:int, "(#{operator} #{left.text} #{right.text})")
      end

      def compile_ternary_call(name, receiver, args, env, path, context)
        x = typed(receiver, :int)
        lo = typed(compile_node(args[0], env, path, context), :int)
        hi = typed(compile_node(args[1], env, path, context), :int)
        case name
        when :between?
          vx = next_let_var(context)
          Term.new(:bool, "(let ((#{vx} #{x.text})) (and (>= #{vx} #{lo.text}) (<= #{vx} #{hi.text})))")
        when :clamp
          record_obligation(context, :clamp, path, "(<= #{lo.text} #{hi.text})")
          vx = next_let_var(context)
          vlo = next_let_var(context)
          vhi = next_let_var(context)
          Term.new(:int, "(let ((#{vx} #{x.text}) (#{vlo} #{lo.text}) (#{vhi} #{hi.text})) (ite (< #{vx} #{vlo}) #{vlo} (ite (> #{vx} #{vhi}) #{vhi} #{vx})))")
        else
          reject!("unsupported call #{name}")
        end
      end

      def record_obligation(context, kind, path, requirement)
        formula = guarded_formula(path, requirement)
        context.obligations << Obligation.new(kind, formula)
      end

      def guarded_formula(path, requirement)
        return requirement if path.empty?

        premise = path.length == 1 ? path.first : "(and #{path.join(' ')})"
        "(=> #{premise} #{requirement})"
      end

      def next_let_var(context)
        index = context.counter[0]
        context.counter[0] = index + 1
        "__let_#{index}"
      end

      def reject!(message) = raise(Unsupported, message)
    end

    class Check
      extend Trustmark
      include InternalArithmetic

      def initialize(z3: "z3", timeout_ms: 2_000)
        @z3 = z3
        @timeout_ms = Integer(timeout_ms)
        raise ArgumentError, "timeout must be between 1 and 60,000 ms" unless (1..60_000).cover?(@timeout_ms)
        @expressions = Expressions.new
      end

      def file(path)
        source(File.read(path))
      end

      contract do
        inputs text: String
        returns Array
        ensures do |text, results|
          !results.empty? && results.all? do |result|
            result.is_a?(Result) && [:proved, :counterexample, :unsupported, :vacuous, :unknown].include?(result.status)
          end
        end
      end
      def source(text)
        parsed = Prism.parse(text)
        return [Result.new("<source>", 1, :unsupported, "invalid Ruby syntax")] unless parsed.success?
        if (hazard = obvious_model_violation(parsed.value))
          return [Result.new("<source>", hazard.location.start_line, :unsupported, "explicit refinement or redefinition of modeled semantics")]
        end
        results = []
        definitions = Hash.new(0)
        constants_state = {
          values: {},
          name_bindings: Hash.new(0),
          written_constants: {},
          invalid_names: {},
          invalid_all: false
        }
        inventory_body(parsed.value.statements, [], nil, definitions, constants_state, true)
        walk(parsed.value.statements, [], nil, false, results, definitions, constants_state)
        results.empty? ? [Result.new("<source>", 1, :unsupported, "no contracts found")] : results
      rescue Unsupported => error
        [Result.new("<source>", 1, :unsupported, error.message)]
      end

      private

      # Refuse visible violations of the model assumptions. This deliberately
      # does not promise detection of indirect or cross-file metaprogramming.
      def obvious_model_violation(node)
        return unless node
        names = [:Integer, :Numeric, :Comparable, :Trustmark]
        case node
        when Prism::ClassNode, Prism::ModuleNode
          return node if names.include?(node.constant_path.name)
        when Prism::ConstantWriteNode, Prism::ConstantAndWriteNode,
             Prism::ConstantOrWriteNode, Prism::ConstantOperatorWriteNode,
             Prism::ConstantTargetNode, Prism::ConstantPathTargetNode
          return node if names.include?(node.name)
        when Prism::ConstantPathWriteNode, Prism::ConstantPathAndWriteNode,
             Prism::ConstantPathOrWriteNode, Prism::ConstantPathOperatorWriteNode
          return node if names.include?(node.target.name)
        when Prism::SingletonClassNode
          expression = node.expression
          if expression.is_a?(Prism::ConstantReadNode) || expression.is_a?(Prism::ConstantPathNode)
            return node if names.include?(expression.name)
          end
        when Prism::CallNode
          return node if [:using, :refine].include?(node.name)
        when Prism::DefNode
          return node if [:contract, :method_added, :singleton_method_added].include?(node.name)
        end
        node.compact_child_nodes.each do |child|
          found = obvious_model_violation(child)
          return found if found
        end
        nil
      end

      # Catch ordinary redefinitions even in reopened class/module bodies.
      # This is a lexical inventory, not Ruby's dynamic constant resolution.
      def inventory_body(statements, scope, container_id, definitions, constants_state, direct_body)
        return unless statements
        return inventory(statements, scope, container_id, definitions, constants_state, false) unless statements.is_a?(Prism::StatementsNode)

        statements.body.each { |child| inventory(child, scope, container_id, definitions, constants_state, direct_body) }
      end

      def inventory(node, scope, container_id, definitions, constants_state, direct_body)
        return unless node

        case node
        when Prism::ClassNode, Prism::ModuleNode
          inventory_container(node, scope, definitions, constants_state, direct_body)
        when Prism::DefNode
          inventory_def(node, scope, definitions, constants_state)
          node.compact_child_nodes.each { |child| scan_constant_hazards(child, constants_state) }
        when Prism::AliasMethodNode
          definitions[[scope, literal_method_name(node.new_name)]] += 1
          record_alias_hazard(node.old_name, constants_state)
        when Prism::UndefNode
          node.names.each { |name| definitions[[scope, literal_method_name(name)]] += 1 }
        when Prism::SymbolNode, Prism::StringNode
          record_dangerous_name(node, constants_state)
        when Prism::InterpolatedSymbolNode
          constants_state[:invalid_all] = true
          node.compact_child_nodes.each { |child| inventory(child, scope, container_id, definitions, constants_state, false) }
        when Prism::ConstantWriteNode
          record_constant_write(node, scope, container_id, constants_state, direct_body)
          inventory(node.value, scope, container_id, definitions, constants_state, false)
        when Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode,
             Prism::ConstantOperatorWriteNode, Prism::ConstantTargetNode
          invalidate_constant_name(constants_state, node.name)
          node.compact_child_nodes.each { |child| inventory(child, scope, container_id, definitions, constants_state, false) }
        when Prism::ConstantPathWriteNode, Prism::ConstantPathOrWriteNode,
             Prism::ConstantPathAndWriteNode, Prism::ConstantPathOperatorWriteNode
          invalidate_constant_path(constants_state, node.target)
          node.compact_child_nodes.each { |child| inventory(child, scope, container_id, definitions, constants_state, false) }
        when Prism::ConstantPathTargetNode
          invalidate_constant_path(constants_state, node)
          node.compact_child_nodes.each { |child| inventory(child, scope, container_id, definitions, constants_state, false) }
        else
          record_call_inventory(node, scope, definitions, constants_state)
          node.compact_child_nodes.each { |child| inventory(child, scope, container_id, definitions, constants_state, false) }
        end
      end

      def inventory_container(node, scope, definitions, constants_state, direct_body)
        record_container_constant(node, constants_state)
        scan_constant_hazards(node.superclass, constants_state) if node.is_a?(Prism::ClassNode) && node.superclass
        child_scope = owner_scope(scope, node.constant_path)
        compact_path = node.constant_path.is_a?(Prism::ConstantPathNode)
        inventory_body(node.body, child_scope, node.object_id, definitions, constants_state, direct_body && !compact_path)
      end

      def scan_constant_hazards(node, constants_state)
        return unless node

        case node
        when Prism::ClassNode, Prism::ModuleNode
          record_container_constant(node, constants_state)
        when Prism::DefNode
          record_def_hazard(node, constants_state)
        when Prism::AliasMethodNode
          record_alias_hazard(node.old_name, constants_state)
        when Prism::SymbolNode, Prism::StringNode
          record_dangerous_name(node, constants_state)
        when Prism::InterpolatedSymbolNode
          constants_state[:invalid_all] = true
        when Prism::ConstantWriteNode, Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode,
             Prism::ConstantOperatorWriteNode, Prism::ConstantTargetNode
          invalidate_constant_name(constants_state, node.name)
        when Prism::ConstantPathWriteNode, Prism::ConstantPathOrWriteNode,
             Prism::ConstantPathAndWriteNode, Prism::ConstantPathOperatorWriteNode
          invalidate_constant_path(constants_state, node.target)
        when Prism::ConstantPathTargetNode
          invalidate_constant_path(constants_state, node)
        when Prism::CallNode
          record_constant_hazards_call(node, constants_state)
        end
        node.compact_child_nodes.each { |child| scan_constant_hazards(child, constants_state) }
      end

      def record_def_hazard(node, constants_state)
        constants_state[:invalid_all] = true if node.name == :const_missing
      end

      def record_container_constant(node, constants_state)
        path = node.constant_path
        return constants_state[:invalid_all] = true unless path.respond_to?(:name) && path.name

        constants_state[:name_bindings][path.name] += 1
      end

      def root_container_scope?(scope)
        scope.empty? || scope == ["Object"] || scope == ["Kernel"] || scope == ["BasicObject"]
      end

      def inventory_def(node, scope, definitions, constants_state)
        constants_state[:invalid_all] = true if node.name == :const_missing
        return if node.receiver

        definitions[[scope, node.name]] += 1
      end

      def record_constant_write(node, scope, container_id, constants_state, direct_body)
        name = node.name
        constants_state[:name_bindings][name] += 1
        constants_state[:written_constants][name] = true
        key = [container_id, name]
        valid_scope = direct_body && !container_id.nil? && !root_container_scope?(scope)
        literal = valid_scope ? integer_constant_literal(node.value) : nil
        return constants_state[:values][key] = literal if literal && constants_state[:name_bindings][name] == 1

        constants_state[:values].delete(key)
      end

      def invalidate_constant_name(constants_state, name)
        constants_state[:name_bindings][name] += 2
        constants_state[:written_constants][name] = true
        constants_state[:invalid_names][name] = true
      end

      def invalidate_constant_path(constants_state, target)
        return constants_state[:invalid_all] = true unless target.respond_to?(:name) && target.name

        invalidate_constant_name(constants_state, target.name)
      end

      def integer_constant_literal(node)
        case node
        when Prism::IntegerNode then node.value
        when Prism::ParenthesesNode then parenthesized_integer_literal(node)
        when Prism::CallNode then unary_integer_literal(node)
        end
      end

      def parenthesized_integer_literal(node)
        body = node.body
        return nil unless body.is_a?(Prism::StatementsNode) && body.body.length == 1

        integer_constant_literal(body.body.first)
      end

      def unary_integer_literal(node)
        return nil unless [:-@, :+@].include?(node.name) && node.receiver && !node.arguments && !node.block && !node.safe_navigation?

        inner = integer_constant_literal(node.receiver)
        return nil unless inner

        node.name == :-@ ? -inner : inner
      end

      def record_call_inventory(node, scope, definitions, constants_state)
        return unless node.is_a?(Prism::CallNode)

        record_constant_hazards_call(node, constants_state)
        return unless !node.receiver || node.receiver.is_a?(Prism::SelfNode)

        record_method_changes(node, scope, definitions)
      end

      def record_constant_hazards_call(node, constants_state)
        record_constant_call(node, constants_state)
        record_send_call(node, constants_state)
        record_eval_call(node, constants_state)
        record_method_lookup_call(node, constants_state)
        record_alias_method_call(node, constants_state)
        record_to_proc_call(node, constants_state)
      end

      def record_constant_call(node, constants_state)
        return unless [:const_set, :remove_const, :autoload].include?(node.name)

        invalidate_named_arg(node.arguments&.arguments&.first, constants_state)
      end

      def record_send_call(node, constants_state)
        return unless [:send, :__send__, :public_send].include?(node.name)

        constants_state[:invalid_all] = true
      end

      def record_eval_call(node, constants_state)
        return unless [:class_eval, :module_eval, :instance_eval, :eval].include?(node.name)

        constants_state[:invalid_all] = true
      end

      def record_method_lookup_call(node, constants_state)
        return unless [:method, :public_method, :instance_method, :public_instance_method].include?(node.name)

        target = literal_name_string(node.arguments&.arguments&.first)
        constants_state[:invalid_all] = true if target.nil? || dangerous_constant_name?(target)
      end

      def record_alias_method_call(node, constants_state)
        return unless node.name == :alias_method

        old_arg = node.arguments&.arguments&.[](1)
        record_alias_hazard(old_arg, constants_state)
      end

      def record_to_proc_call(node, constants_state)
        return constants_state[:invalid_all] = true if [:to_sym, :intern].include?(node.name)
        return unless node.name == :to_proc
        return if node.receiver.is_a?(Prism::SymbolNode) && !dangerous_constant_name?(node.receiver.unescaped)

        constants_state[:invalid_all] = true
      end

      def record_alias_hazard(node, constants_state)
        name = literal_name_string(node)
        constants_state[:invalid_all] = true if name.nil? || dangerous_constant_name?(name)
      end

      def record_dangerous_name(node, constants_state)
        name = literal_name_string(node)
        constants_state[:invalid_all] = true if name && dangerous_constant_name?(name)
      end

      def dangerous_constant_name?(text)
        text.valid_encoding? && text.ascii_only? && DANGEROUS_CONSTANT_METHODS.include?(text)
      end

      def invalidate_named_arg(arg, constants_state)
        name = literal_name_string(arg)
        return constants_state[:invalid_names][name.to_sym] = true if name && name.valid_encoding?

        constants_state[:invalid_all] = true
      end

      def literal_name_string(node)
        return node.unescaped if node.is_a?(Prism::SymbolNode) || node.is_a?(Prism::StringNode)

        nil
      end

      def resolve_lexical_constants(scope, container_id, ambiguous_nesting, constants_state)
        return {} if ambiguous_nesting || container_id.nil? || constants_state[:invalid_all] || root_container_scope?(scope)
        return {} if scope_rebound?(scope, constants_state)

        resolved = {}
        constants_state[:values].each do |(entry_container_id, name), value|
          next unless entry_container_id == container_id
          next unless constants_state[:name_bindings][name] == 1
          next if constants_state[:invalid_names][name]

          resolved[name] = value
        end
        resolved
      end

      def scope_rebound?(scope, constants_state)
        scope.any? do |segment|
          sym = segment.to_sym
          constants_state[:written_constants][sym] || constants_state[:invalid_names][sym]
        end
      end

      def literal_method_name(node)
        unless node.is_a?(Prism::SymbolNode) || node.is_a?(Prism::StringNode)
          reject!("dynamic method declaration or removal")
        end
        node.unescaped.to_sym
      end

      def record_method_changes(node, scope, definitions)
        args = node.arguments&.arguments || []
        case node.name
        when :alias_method, :define_method
          definitions[[scope, literal_method_name(args.first)]] += 1
        when :remove_method, :undef_method, :attr_reader, :attr_writer, :attr_accessor, :attr
          args.each do |argument|
            name = literal_method_name(argument)
            definitions[[scope, name]] += 1 unless node.name == :attr_writer
            definitions[[scope, :"#{name}="]] += 1 if [:attr_writer, :attr_accessor].include?(node.name)
          end
        end
      end

      def owner_scope(scope, path)
        case path
        when Prism::ConstantReadNode then scope + [path.name.to_s]
        when Prism::ConstantPathNode
          parent = path.parent ? owner_scope(scope, path.parent) : []
          parent + [path.name.to_s]
        else reject!("dynamic class or module owner")
        end
      end

      def walk(statements, scope, container_id, ambiguous_nesting, results, definitions, constants_state)
        unless statements.nil? || statements.is_a?(Prism::StatementsNode)
          report_nested(statements, scope, results)
          return
        end
        nodes = statements&.body || []
        enabled = false
        nodes.each_with_index do |node, index|
          if trustmark_extension?(node)
            enabled = true
            next
          end
          if node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)
            child_scope = owner_scope(scope, node.constant_path)
            compact_path = node.constant_path.is_a?(Prism::ConstantPathNode)
            walk(node.body, child_scope, node.object_id, ambiguous_nesting || compact_path, results, definitions, constants_state)
          elsif self_singleton_class?(node)
            walk_singleton_class(node.body, scope, results)
          elsif invariant_declaration?(node)
            report_nested(node.block, scope, results)
          elsif runtime_only_contract_node?(node)
            verify_runtime_only_contract_node(nodes, index, node, scope, results)
          elsif contract_declaration?(node)
            verify_contract_node(nodes, index, node, scope, container_id, ambiguous_nesting, enabled, results, definitions, constants_state)
          else
            report_nested(node, scope, results)
          end
        end
      end

      def self_singleton_class?(node)
        node.is_a?(Prism::SingletonClassNode) && node.expression.is_a?(Prism::SelfNode)
      end

      def walk_singleton_class(statements, scope, results)
        return report_nested(statements, scope, results) unless statements.nil? || statements.is_a?(Prism::StatementsNode)

        nodes = statements&.body || []
        nodes.each_with_index do |node, index|
          if invariant_declaration?(node)
            report_nested(node.block, scope, results)
          elsif runtime_only_contract_node?(node)
            verify_runtime_only_contract_node(nodes, index, node, scope, results)
          else
            report_nested(node, scope, results)
          end
        end
      end

      def verify_runtime_only_contract_node(nodes, index, node, scope, results)
        method = nodes[contracted_method_index(nodes, index)]
        unless method.is_a?(Prism::DefNode)
          results << Result.new(scope.join("::"), node.location.start_line, :unsupported, "contract must immediately precede a method")
        end
        report_nested(node.block, scope, results)
      end

      def runtime_only_contract_node?(node)
        contract_declaration?(node) && runtime_only_contract?(node)
      end

      def verify_contract_node(nodes, index, node, scope, container_id, ambiguous_nesting, enabled, results, definitions, constants_state)
        method = nodes[contracted_method_index(nodes, index)]
        unless method.is_a?(Prism::DefNode)
          results << Result.new(scope.join("::"), node.location.start_line, :unsupported, "contract must immediately precede a method")
          return
        end

        name = [scope.join("::"), method.name].join("#")
        return results << Result.new(name, method.location.start_line, :unsupported, "requires preceding extend Trustmark in the same lexical scope") unless enabled
        return results << Result.new(name, method.location.start_line, :unsupported, "duplicate method declaration") if definitions[[scope, method.name]] != 1

        method_index = nodes.index(method)
        return results << Result.new(name, method.location.start_line, :unsupported, "sig layout is not a recognized contract declaration") unless canonical_declaration_window?(nodes, index, method_index)

        lexical_constants = resolve_lexical_constants(scope, container_id, ambiguous_nesting, constants_state)
        results << verify(name, node, method, nodes, index, lexical_constants)
      end

      def trustmark_extension?(node)
        return false unless node.is_a?(Prism::CallNode) && !node.receiver && node.name == :extend && !node.block

        args = node.arguments&.arguments
        return false unless args&.length == 1

        arg = args.first
        return true if arg.is_a?(Prism::ConstantReadNode) && arg.name == :Trustmark

        trustmark_scope_call?(arg)
      end

      def trustmark_scope_call?(arg)
        return false unless arg.is_a?(Prism::CallNode) && arg.name == :scope && !arg.block && !arg.safe_navigation?
        return false unless arg.receiver.is_a?(Prism::ConstantReadNode) && arg.receiver.name == :Trustmark

        scope_args = arg.arguments&.arguments
        scope_args&.length == 1 && scope_args.first.is_a?(Prism::SymbolNode)
      end

      def invariant_declaration?(node)
        node.is_a?(Prism::CallNode) && !node.receiver && node.name == :invariant && !node.arguments && node.block.is_a?(Prism::BlockNode)
      end

      def runtime_only_contract?(declaration)
        return false unless declaration.block.is_a?(Prism::BlockNode) && !declaration.arguments && !declaration.block.parameters

        fields = declaration.block.body&.body || []
        has_runtime_only = fields.any? { |field| bare_clause?(field, :runtime_only) }
        has_pure = fields.any? { |field| bare_clause?(field, :pure) }
        has_runtime_only && !has_pure
      end

      def bare_clause?(node, name)
        node.is_a?(Prism::CallNode) && !node.receiver && node.name == name && !node.arguments && !node.block
      end

      # Sorbet `sig` declarations may sit between a contract and the method.
      # Sig types are not solver assumptions; Trustmark still requires its own
      # inputs/returns clauses for proof.
      def contracted_method_index(nodes, index)
        cursor = adjacent_method_index(index)
        cursor += 1 while cursor < nodes.length && declaration_gap?(nodes[cursor])
        cursor
      end

      def canonical_declaration_window?(nodes, contract_index, method_index)
        return false unless method_index && contract_index && method_index > contract_index

        between = nodes[(contract_index + 1)...method_index]
        return false unless between.all? { |node| declaration_gap?(node) }

        sigs = between.select { |node| sorbet_sig?(node) }
        cursor = contract_index - 1
        separated = false
        while cursor >= 0 && !method_definition?(nodes[cursor])
          node = nodes[cursor]
          if uncertain_sig?(node)
            return false
          elsif sorbet_sig?(node)
            return false if separated
            sigs << node
          elsif !visibility_modifier?(node)
            separated = true
          end
          cursor -= 1
        end
        return false if sigs.length > 1
        return true if sigs.empty?

        plain_sig?(sigs.first.block)
      end

      def uncertain_sig?(node)
        return false if sorbet_sig?(node) || visibility_modifier?(node) || contract_declaration?(node)
        contains_sig?(node)
      end

      def contains_sig?(node)
        return false unless node
        return true if node.is_a?(Prism::CallNode) && node.name == :sig
        node.compact_child_nodes.any? { |child| contains_sig?(child) }
      end

      def method_definition?(node)
        node.is_a?(Prism::DefNode)
      end

      def declaration_gap?(node)
        sorbet_sig?(node) || visibility_modifier?(node)
      end

      def visibility_modifier?(node)
        node.is_a?(Prism::CallNode) && !node.receiver && [:private, :protected, :public].include?(node.name) && node.arguments.nil? && !node.block
      end

      def sorbet_sig?(node)
        node.is_a?(Prism::CallNode) && !node.receiver && node.name == :sig && node.block
      end

      # A void or abstract sig changes the runtime return or dispatch. The
      # Integer model must not report those methods proved.
      def reject_runtime_divergent_sig!(nodes, contract_index, method)
        return unless contract_index

        method_index = nodes.index(method)
        return unless method_index

        reject!("sig layout is not a recognized contract declaration") unless canonical_declaration_window?(nodes, contract_index, method_index)
      end

      def contract_declaration?(node)
        node.is_a?(Prism::CallNode) && !node.receiver && node.name == :contract
      end

      def plain_sig?(node)
        return false unless node
        return false if divergent_sig?(node)
        names = sig_call_names(node)
        return false if names.empty?
        return false unless names.all? { |name| [:params, :returns].include?(name) }

        integer_sig_types?(node)
      end

      def integer_sig_types?(node)
        types = []
        collect_sig_types(node, types)
        types.any? && types.all? { |type| type == "Integer" }
      end

      def collect_sig_types(node, types)
        return unless node
        if node.is_a?(Prism::CallNode) && [:params, :returns].include?(node.name)
          node.arguments&.arguments&.each do |argument|
            if argument.is_a?(Prism::KeywordHashNode)
              argument.elements.each { |element| types << element.value.slice if element.is_a?(Prism::AssocNode) }
            else
              types << argument.slice
            end
          end
        end
        node.compact_child_nodes.each { |child| collect_sig_types(child, types) }
      end

      def sig_call_names(node)
        return [] unless node
        names = []
        if node.is_a?(Prism::StatementsNode)
          node.body.each { |child| names.concat(sig_call_names(child)) }
        elsif node.is_a?(Prism::CallNode)
          names << node.name
          names.concat(sig_call_names(node.receiver)) if node.receiver
        elsif node.is_a?(Prism::BlockNode) || node.is_a?(Prism::ParenthesesNode)
          names.concat(sig_call_names(node.body))
        end
        names
      end

      def divergent_sig?(node)
        return false unless node
        if node.is_a?(Prism::CallNode) && [:void, :abstract].include?(node.name)
          return true
        end
        return true if node.is_a?(Prism::ParenthesesNode) && divergent_sig?(node.body)
        node.compact_child_nodes.any? { |child| divergent_sig?(child) }
      end

      def report_nested(node, scope, results)
        return unless node
        if node.is_a?(Prism::CallNode) && node.name == :contract
          results << Result.new(scope.join("::"), node.location.start_line, :unsupported, "dynamic or nested contract declaration")
        end
        node.compact_child_nodes.each { |child| report_nested(child, scope, results) }
      end

      def verify(name, declaration, method, nodes = [], contract_index = nil, lexical_constants = {})
        line = method.location.start_line
        reject!("class methods are runtime-checked and unsupported for proof") if method.receiver
        reject_runtime_divergent_sig!(nodes, contract_index, method)
        reject!("contract must contain a regular block") unless declaration.block.is_a?(Prism::BlockNode) && !declaration.arguments && !declaration.block.parameters
        parameters = parameter_names(method.parameters)
        fields = declaration.block.body&.body || []
        reject!("empty declaration") if fields.empty?
        clauses = Hash.new { |h, k| h[k] = [] }
        fields.each do |field|
          reject!("contract cannot be both pure and runtime_only") if bare_clause?(field, :runtime_only)
          reject!("unsupported contract declaration") unless field.is_a?(Prism::CallNode) && !field.receiver && [:inputs, :returns, :requires, :ensures, :pure].include?(field.name)
          clauses[field.name] << field
        end

        inputs = single(clauses, :inputs)
        hash = inputs.arguments&.arguments
        reject!("inputs must declare Integer arguments") unless !inputs.block && hash&.length == 1 && hash.first.is_a?(Prism::KeywordHashNode)
        names = hash.first.elements.map do |entry|
          reject!("only named Integer inputs supported") unless entry.is_a?(Prism::AssocNode) && entry.key.is_a?(Prism::SymbolNode) && integer_type?(entry.value)
          entry.key.unescaped.to_sym
        end
        reject!("inputs must match method parameter names/order") unless names == parameters
        returns = single(clauses, :returns)
        reject!("returns Integer required") unless !returns.block && returns.arguments&.arguments&.length == 1 && integer_type?(returns.arguments.arguments.first)
        pure = single(clauses, :pure)
        reject!("pure must be a bare declaration") if pure.arguments || pure.block
        reject!("at least one ensures clause is required") if clauses[:ensures].empty?

        variables = parameters.each_index.map { |i| Term.new(:int, "a#{i}") }
        environment = parameters.zip(variables).to_h
        counter = [0]

        preconditions = []
        pre_obligation_groups = []
        clauses[:requires].each do |clause|
          obs = []
          ctx = CompileContext.new(constants: lexical_constants, obligations: obs, counter: counter)
          pre_term = predicate(clause, variables, ctx)
          pre_obligation_groups << [preconditions.dup, obs]
          preconditions << pre_term
        end

        body_obligations = []
        body_ctx = CompileContext.new(constants: lexical_constants, obligations: body_obligations, counter: counter)
        body = @expressions.typed(@expressions.compile(method.body, environment, body_ctx), :int)

        result_var = Term.new(:int, "__result")
        post_obligations = []
        post_ctx = CompileContext.new(constants: lexical_constants, obligations: post_obligations, counter: counter)
        postconditions = clauses[:ensures].map { |clause| predicate(clause, variables + [result_var], post_ctx) }

        pre = conjunction(preconditions)
        post = conjunction(postconditions)
        base_prefix = ["(set-option :timeout #{@timeout_ms})", "(set-option :produce-models true)", "(set-logic QF_NIA)"]
        base_prefix += variables.map { |variable| "(declare-const #{variable.text} Int)" }
        prefix = base_prefix + ["(assert #{pre})"]

        feasibility, detail = solve(prefix)
        return Result.new(name, line, :vacuous, "preconditions are unsatisfiable") if feasibility == "unsat"
        return Result.new(name, line, :unknown, "precondition feasibility: #{detail}") unless feasibility == "sat"

        pre_obligation_groups.each do |preceding, obs|
          next if obs.empty?

          failure = verify_obligations(name, line, base_prefix + ["(assert #{conjunction(preceding)})"], obs, parameters, variables)
          return failure if failure
        end

        body_failure = verify_obligations(name, line, prefix, body_obligations, parameters, variables)
        return body_failure if body_failure

        with_result = prefix + ["(declare-const __result Int)", "(assert (= __result #{body.text}))"]
        post_failure = verify_obligations(name, line, with_result, post_obligations, parameters, variables)
        return post_failure if post_failure

        status, detail = solve(with_result + ["(assert (not #{post}))"])
        case status
        when "unsat" then Result.new(name, line, :proved, "no counterexample in the supported Integer model")
        when "sat"
          _, model = solve(with_result + ["(assert (not #{post}))"], variables: variables)
          Result.new(name, line, :counterexample, format_counterexample(parameters, variables, model))
        else
          Result.new(name, line, :unknown, detail)
        end
      rescue Unsupported => error
        Result.new(name, line, :unsupported, error.message)
      rescue SystemCallError, IOError => error
        Result.new(name, line, :unknown, "Z3 unavailable or failed: #{error.class}")
      end

      def verify_obligations(name, line, prefix, obligations, parameters, variables)
        return nil if obligations.empty?

        combined = conjunction(obligations.map(&:formula))
        status, = solve(prefix + ["(assert (not #{combined}))"])
        return nil if status == "unsat"

        obligations.each do |obligation|
          ob_status, ob_detail = solve(prefix + ["(assert (not #{obligation.formula}))"])
          next if ob_status == "unsat"
          return Result.new(name, line, :unknown, ob_detail) unless ob_status == "sat"

          _, model = solve(prefix + ["(assert (not #{obligation.formula}))"], variables: variables)
          reason = OBLIGATION_MESSAGES.fetch(obligation.kind)
          return Result.new(name, line, :counterexample, "#{reason}: #{format_counterexample(parameters, variables, model)}")
        end
        nil
      end

      def format_counterexample(parameters, variables, model)
        "#{parameters.zip(variables.map(&:text)).map { |n, v| "#{n}=#{v}" }.join(', ')}; #{model}"
      end

      def predicate(clause, values, context)
        block = clause.block
        reject!("predicate must be a block") unless !clause.arguments && block.is_a?(Prism::BlockNode)
        params = block.parameters
        reject!("predicate must use explicit positional arguments") unless params.is_a?(Prism::BlockParametersNode) && params.locals.empty?
        names = parameter_names(params.parameters)
        reject!("predicate argument count mismatch") unless names.length == values.length
        @expressions.typed(@expressions.compile(block.body, names.zip(values).to_h, context), :bool).text
      end

      contract do
        returns Array
        ensures { |parameters, names| names.all? { |name| name.is_a?(Symbol) } && names.uniq == names }
      end
      def parameter_names(parameters)
        return [] unless parameters
        reject!("optional and keyword parameters are runtime-checked and unsupported for proof") unless parameters.optionals.empty? && !parameters.rest && parameters.posts.empty? && parameters.keywords.empty? && !parameters.keyword_rest && !parameters.block
        reject!("destructuring not supported") unless parameters.requireds.all? { |p| p.is_a?(Prism::RequiredParameterNode) }
        names = parameters.requireds.map(&:name)
        reject!("duplicate parameter names are not supported") unless names.uniq == names
        names
      end

      def integer_type?(node)
        node.is_a?(Prism::ConstantReadNode) && node.name == :Integer
      end

      def single(clauses, name)
        reject!("exactly one #{name} declaration required for proof") unless clauses[name].length == 1
        clauses[name].first
      end

      contract do
        inputs terms: Array
        returns String
        requires { |terms| terms.all? { |term| term.is_a?(String) && !term.empty? } }
        ensures do |terms, result|
          if terms.empty?
            result == "true"
          elsif terms.length == 1
            result == terms.first
          else
            result == "(and #{terms.join(' ')})"
          end
        end
      end
      def conjunction(terms)
        terms.empty? ? "true" : terms.length == 1 ? terms.first : "(and #{terms.join(' ')})"
      end

      def solve(prefix, variables: nil)
        query = prefix + ["(check-sat)"]
        query << "(get-value (#{variables.map(&:text).join(' ')}))" if variables && !variables.empty?
        output, error, process = run_solver(query.join("\n") + "\n")
        return ["unknown", "solver exceeded wall-clock deadline"] unless process
        lines = output.lines.map(&:strip)
        status = lines.first
        valid = process.success? && error.strip.empty? &&
          ["sat", "unsat", "unknown"].include?(status) &&
          lines.none? { |line| line.start_with?("(error") }
        valid &&= lines.length == 1 unless variables && status == "sat"
        return ["unknown", "unexpected solver output or nonzero exit"] unless valid
        [status, lines.drop(1).join(" ").empty? ? status : lines.drop(1).join(" ")]
      end

      # Z3's own timeout covers solving, not startup or I/O. Bound the entire
      # interaction independently, and reap the child even on timeout.
      def run_solver(input)
        Open3.popen3(@z3, "-in", "-smt2") do |stdin, stdout, stderr, wait|
          readers = [stdout, stderr].map { |io| Thread.new { io.read } }
          begin
            Timeout.timeout(solver_deadline_ms(@timeout_ms) / 1000.0) do
              stdin.write(input)
              stdin.close
              [*readers.map(&:value), wait.value]
            end
          rescue Timeout::Error
            ["", "", nil]
          ensure
            if wait.alive?
              begin
                Process.kill("KILL", wait.pid)
              rescue Errno::ESRCH
                # Child exited between the liveness check and signal.
              end
            end
            stdin.close unless stdin.closed?
            readers.each { |thread| thread.kill if thread.alive? }
            readers.each(&:join)
          end
        end
      end

      def reject!(message) = raise(Unsupported, message)
    end
  end
end
