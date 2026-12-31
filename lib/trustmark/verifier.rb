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
    Param = Data.define(:kind, :name, :sort, :default_term)
    Obligation = Data.define(:kind, :formula)
    CompiledHelper = Data.define(:name, :fn_name, :pre_fn_name, :params, :return_sort, :define_funs)
    CompileContext = Data.define(:constants, :obligations, :counter, :helpers, :used_helpers)
    MethodSpec = Data.define(
      :slot, :name, :line, :declaration, :method, :nodes, :contract_index,
      :scope, :container_id, :ambiguous_nesting, :singleton
    )
    Result = Data.define(:name, :line, :status, :detail)

    OBLIGATION_MESSAGES = {
      divisor: "division/modulo requires proved positive divisor",
      clamp: "clamp requires proved min <= max",
      callee_pre: "called helper precondition not proved"
    }.freeze

    SMT_SORTS = { int: "Int", bool: "Bool" }.freeze

    DANGEROUS_CONSTANT_METHODS = %w[
      const_set remove_const autoload send __send__ public_send
      eval class_eval class_exec module_eval module_exec instance_eval instance_exec
      to_sym intern to_proc method public_method instance_method public_instance_method
    ].freeze

    require_relative "verifier/internal_arithmetic"

    class Expressions
      extend Trustmark
      include InternalArithmetic

      def compile(node, env, context = nil)
        ctx = context || CompileContext.new(constants: {}, obligations: [], counter: [0], helpers: {}, used_helpers: {})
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
        inner_context = CompileContext.new(
          constants: context.constants,
          obligations: inner_obligations,
          counter: context.counter,
          helpers: context.helpers,
          used_helpers: context.used_helpers
        )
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
        reject!("unsupported receiver/block") if node.block || node.safe_navigation? || node.attribute_write?
        return compile_helper_call(node, env, path, context) if helper_call_receiver?(node)

        receiver = compile_node(node.receiver, env, path, context)
        args = node.arguments&.arguments || []
        return compile_unary_call(node.name, receiver, context) if args.empty?
        return compile_binary_call(node.name, receiver, args.first, env, path, context) if args.length == 1
        return compile_ternary_call(node.name, receiver, args, env, path, context) if args.length == 2

        reject!("unsupported call #{node.name}")
      end

      def helper_call_receiver?(node)
        node.receiver.nil? || node.receiver.is_a?(Prism::SelfNode)
      end

      def compile_helper_call(node, env, path, context)
        reject!("attribute writer helper call is unsupported") if node.name.to_s.end_with?("=")
        helper = context.helpers[node.name]
        reject!("unsupported call #{node.name}") unless helper

        bound_args = bind_helper_call_arguments(node.arguments, helper, env, path, context)
        context.used_helpers[helper.name] = helper
        arg_list = bound_args.map(&:text).join(" ")
        pre_call = bound_args.empty? ? helper.pre_fn_name : "(#{helper.pre_fn_name} #{arg_list})"
        record_obligation(context, :callee_pre, path, pre_call)
        call_text = bound_args.empty? ? helper.fn_name : "(#{helper.fn_name} #{arg_list})"
        Term.new(helper.return_sort, call_text)
      end

      def bind_helper_call_arguments(arguments_node, helper, env, path, context)
        raw_args = arguments_node&.arguments || []
        positional_nodes, keyword_nodes = split_call_arguments(raw_args)
        positional_params = helper.params.select { |p| [:req, :opt].include?(p.kind) }
        keyword_params = helper.params.select { |p| [:keyreq, :key].include?(p.kind) }
        reject!("wrong number of arguments for helper #{helper.name}") if positional_nodes.length > positional_params.length

        bound = {}
        bind_positional_call_args(positional_params, positional_nodes, bound, helper.name, env, path, context)
        bind_keyword_call_args(keyword_params, keyword_nodes, bound, helper.name, env, path, context)
        helper.params.map { |param| bound.fetch(param.name) }
      end

      def split_call_arguments(raw_args)
        return [[], {}] if raw_args.empty?

        if raw_args.last.is_a?(Prism::KeywordHashNode)
          positional = raw_args[0...-1]
          keywords = extract_call_keywords(raw_args.last)
          return [positional, keywords]
        end

        [raw_args, {}]
      end

      def extract_call_keywords(hash_node)
        keywords = {}
        hash_node.elements.each do |element|
          reject!("unsupported keyword argument") unless element.is_a?(Prism::AssocNode) && element.key.is_a?(Prism::SymbolNode)

          key = element.key.unescaped.to_sym
          reject!("duplicate keyword argument #{key}") if keywords.key?(key)
          keywords[key] = element.value
        end
        keywords
      end

      def bind_positional_call_args(params, nodes, bound, helper_name, env, path, context)
        params.each_with_index do |param, index|
          if index < nodes.length
            bound[param.name] = typed(compile_node(nodes[index], env, path, context), param.sort)
          elsif param.kind == :opt
            bound[param.name] = param.default_term
          else
            reject!("wrong number of arguments for helper #{helper_name}")
          end
        end
      end

      def bind_keyword_call_args(params, keyword_nodes, bound, helper_name, env, path, context)
        remaining = keyword_nodes.dup
        params.each do |param|
          if remaining.key?(param.name)
            bound[param.name] = typed(compile_node(remaining.delete(param.name), env, path, context), param.sort)
          elsif param.kind == :key
            bound[param.name] = param.default_term
          else
            reject!("missing keyword #{param.name} for helper #{helper_name}")
          end
        end
        reject!("unknown keyword for helper #{helper_name}") unless remaining.empty?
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
        results, specs, constants_state = collect_source(text)
        return results unless specs

        verify_specs(specs, results, constants_state)
        results.empty? ? [Result.new("<source>", 1, :unsupported, "no contracts found")] : results
      rescue Unsupported => error
        [Result.new("<source>", 1, :unsupported, error.message)]
      end

      def inspect_specs(text)
        _results, specs, _constants_state = collect_source(text)
        specs || []
      rescue Unsupported
        []
      end

      def spec_return_sort(spec)
        clauses = parse_contract_clauses(spec.declaration)
        parse_returns_clause(clauses)
      rescue Unsupported
        nil
      end

      def verify_target(text, target_name, target_line = nil)
        results, specs, constants_state = collect_source(text)
        return results.first unless specs

        target = find_target_spec(specs, target_name, target_line)
        return Result.new(target_name, target_line || 1, :unsupported, "target method not found") unless target

        group = specs.select { |spec| spec.container_id == target.container_id && spec.singleton == target.singleton }
        filtered = transitive_spec_group(group, target)
        verify_spec_group(filtered, results, constants_state, [0])
        results[target.slot]
      rescue Unsupported => error
        Result.new(target_name, target_line || 1, :unsupported, error.message)
      end

      private

      def collect_source(text)
        parsed = Prism.parse(text)
        return [[Result.new("<source>", 1, :unsupported, "invalid Ruby syntax")], nil, nil] unless parsed.success?
        if (hazard = obvious_model_violation(parsed.value))
          return [[Result.new("<source>", hazard.location.start_line, :unsupported, "explicit refinement or redefinition of modeled semantics")], nil, nil]
        end

        results = []
        specs = []
        inventory_state = {
          definitions: Hash.new(0),
          singleton_definitions: Hash.new(0),
          singleton_invalid_names: {},
          singleton_invalid_scopes: {},
          singleton_invalid_all: false
        }
        constants_state = {
          values: {},
          name_bindings: Hash.new(0),
          written_constants: {},
          invalid_names: {},
          invalid_all: false
        }
        inventory_body(parsed.value.statements, [], nil, inventory_state, constants_state, true, false)
        walk(parsed.value.statements, [], nil, false, results, specs, inventory_state, constants_state)
        [results, specs, constants_state]
      end

      def find_target_spec(specs, target_name, target_line)
        exact = specs.find { |spec| spec.name == target_name && spec.line == target_line }
        return exact if exact

        specs.find { |spec| spec.name == target_name }
      end

      def transitive_spec_group(group, target)
        by_name = group.each_with_object({}) { |spec, map| map[spec.method.name] = spec }
        deps = group.each_with_object({}) { |spec, map| map[spec.method.name] = helper_dependencies(spec, by_name) }
        needed = {}
        queue = [target.method.name]
        while (name = queue.shift)
          collect_needed_spec(name, by_name, deps, needed, queue)
        end
        group.select { |spec| needed.key?(spec.method.name) }
      end

      def collect_needed_spec(name, by_name, deps, needed, queue)
        return if needed.key?(name) || !by_name.key?(name)

        needed[name] = true
        deps[name].each { |dep_name| queue << dep_name unless needed.key?(dep_name) }
      end

      # Refuse visible violations of the model assumptions. This deliberately
      # does not promise detection of indirect or cross-file metaprogramming.
      def obvious_model_violation(node)
        return unless node
        names = [:Integer, :Numeric, :Comparable, :TrueClass, :FalseClass, :Boolean, :Trustmark]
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
      def inventory_body(statements, scope, container_id, inventory_state, constants_state, direct_body, singleton_context)
        return unless statements
        return inventory(statements, scope, container_id, inventory_state, constants_state, false, singleton_context) unless statements.is_a?(Prism::StatementsNode)

        statements.body.each { |child| inventory(child, scope, container_id, inventory_state, constants_state, direct_body, singleton_context) }
      end

      def inventory(node, scope, container_id, inventory_state, constants_state, direct_body, singleton_context)
        return unless node

        case node
        when Prism::ClassNode, Prism::ModuleNode
          inventory_container(node, scope, inventory_state, constants_state, direct_body)
        when Prism::SingletonClassNode
          inventory_singleton_class(node, scope, container_id, inventory_state, constants_state)
        when Prism::DefNode
          inventory_def(node, scope, inventory_state, constants_state, singleton_context)
          node.compact_child_nodes.each { |child| scan_constant_hazards(child, constants_state) }
        when Prism::AliasMethodNode
          record_alias_definition(node, scope, inventory_state, singleton_context)
          record_alias_hazard(node.old_name, constants_state)
        when Prism::UndefNode
          record_undef_definitions(node, scope, inventory_state, singleton_context)
        when Prism::SymbolNode, Prism::StringNode
          record_dangerous_name(node, constants_state)
        when Prism::InterpolatedSymbolNode
          constants_state[:invalid_all] = true
          node.compact_child_nodes.each { |child| inventory(child, scope, container_id, inventory_state, constants_state, false, singleton_context) }
        when Prism::ConstantWriteNode
          record_constant_write(node, scope, container_id, constants_state, direct_body)
          inventory(node.value, scope, container_id, inventory_state, constants_state, false, singleton_context)
        when Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode,
             Prism::ConstantOperatorWriteNode, Prism::ConstantTargetNode
          invalidate_constant_name(constants_state, node.name)
          node.compact_child_nodes.each { |child| inventory(child, scope, container_id, inventory_state, constants_state, false, singleton_context) }
        when Prism::ConstantPathWriteNode, Prism::ConstantPathOrWriteNode,
             Prism::ConstantPathAndWriteNode, Prism::ConstantPathOperatorWriteNode
          invalidate_constant_path(constants_state, node.target)
          node.compact_child_nodes.each { |child| inventory(child, scope, container_id, inventory_state, constants_state, false, singleton_context) }
        when Prism::ConstantPathTargetNode
          invalidate_constant_path(constants_state, node)
          node.compact_child_nodes.each { |child| inventory(child, scope, container_id, inventory_state, constants_state, false, singleton_context) }
        else
          record_call_inventory(node, scope, inventory_state, constants_state, singleton_context)
          node.compact_child_nodes.each { |child| inventory(child, scope, container_id, inventory_state, constants_state, false, singleton_context) }
        end
      end

      def inventory_container(node, scope, inventory_state, constants_state, direct_body)
        record_container_constant(node, constants_state)
        scan_constant_hazards(node.superclass, constants_state) if node.is_a?(Prism::ClassNode) && node.superclass
        child_scope = owner_scope(scope, node.constant_path)
        compact_path = node.constant_path.is_a?(Prism::ConstantPathNode)
        inventory_body(node.body, child_scope, node.object_id, inventory_state, constants_state, direct_body && !compact_path, false)
      end

      def inventory_singleton_class(node, scope, container_id, inventory_state, constants_state)
        if node.expression.is_a?(Prism::SelfNode) && !scope.empty?
          inventory_body(node.body, scope, container_id, inventory_state, constants_state, false, true)
          return
        end

        scan_constant_hazards(node.expression, constants_state)
        scan_external_singleton_hazards(node.body, inventory_state, constants_state)
      end

      def scan_external_singleton_hazards(node, inventory_state, constants_state)
        return unless node

        scan_constant_hazards(node, constants_state)
        record_external_singleton_node(node, inventory_state)
        node.compact_child_nodes.each { |child| scan_external_singleton_hazards(child, inventory_state, constants_state) }
      end

      def record_external_singleton_node(node, inventory_state)
        case node
        when Prism::DefNode
          inventory_state[:singleton_invalid_names][node.name] = true
        when Prism::AliasMethodNode
          mark_invalid_singleton_arg(node.new_name, inventory_state)
        when Prism::UndefNode
          node.names.each { |name| mark_invalid_singleton_arg(name, inventory_state) }
        when Prism::CallNode
          record_external_singleton_call(node, inventory_state)
        end
      end

      def record_external_singleton_call(node, inventory_state)
        args = node.arguments&.arguments || []
        return mark_invalid_singleton_arg(args.first, inventory_state) if [:alias_method, :define_method, :define_singleton_method].include?(node.name)
        return mark_external_module_function(args, inventory_state) if node.name == :module_function
        return unless [:remove_method, :undef_method, :attr_reader, :attr_writer, :attr_accessor, :attr].include?(node.name)

        args.each { |arg| mark_invalid_singleton_arg(arg, inventory_state) }
      end

      def mark_external_module_function(args, inventory_state)
        return inventory_state[:singleton_invalid_all] = true if args.empty?

        args.each { |arg| mark_external_module_function_arg(arg, inventory_state) }
      end

      def mark_external_module_function_arg(arg, inventory_state)
        return inventory_state[:singleton_invalid_names][arg.name] = true if arg.is_a?(Prism::DefNode)

        mark_invalid_singleton_arg(arg, inventory_state)
      end

      def mark_invalid_singleton_arg(arg, inventory_state)
        name = literal_name_string(arg)
        return inventory_state[:singleton_invalid_names][name.to_sym] = true if name && name.valid_encoding?

        inventory_state[:singleton_invalid_all] = true
      end

      def record_alias_definition(node, scope, inventory_state, singleton_context)
        table = singleton_context ? inventory_state[:singleton_definitions] : inventory_state[:definitions]
        table[[scope, literal_method_name(node.new_name)]] += 1
      end

      def record_undef_definitions(node, scope, inventory_state, singleton_context)
        table = singleton_context ? inventory_state[:singleton_definitions] : inventory_state[:definitions]
        node.names.each { |name| table[[scope, literal_method_name(name)]] += 1 }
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

      def inventory_def(node, scope, inventory_state, constants_state, singleton_context)
        constants_state[:invalid_all] = true if node.name == :const_missing
        return record_singleton_context_def(node, scope, inventory_state) if singleton_context
        return inventory_state[:definitions][[scope, node.name]] += 1 unless node.receiver
        return inventory_state[:singleton_definitions][[scope, node.name]] += 1 if node.receiver.is_a?(Prism::SelfNode)

        inventory_state[:singleton_invalid_names][node.name] = true
      end

      def record_singleton_context_def(node, scope, inventory_state)
        return inventory_state[:singleton_definitions][[scope, node.name]] += 1 unless node.receiver
        return if node.receiver.is_a?(Prism::SelfNode)

        inventory_state[:singleton_invalid_names][node.name] = true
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

      def record_call_inventory(node, scope, inventory_state, constants_state, singleton_context)
        return unless node.is_a?(Prism::CallNode)

        record_constant_hazards_call(node, constants_state)
        record_external_singleton_mutation_call(node, inventory_state, constants_state)
        return unless !node.receiver || node.receiver.is_a?(Prism::SelfNode)

        record_method_changes(node, scope, inventory_state, singleton_context)
      end

      def record_external_singleton_mutation_call(node, inventory_state, constants_state)
        scan_external_singleton_hazards(node.block, inventory_state, constants_state) if singleton_eval_block?(node)
        return if !node.receiver || node.receiver.is_a?(Prism::SelfNode)
        return mark_invalid_singleton_arg(node.arguments&.arguments&.first, inventory_state) if node.name == :define_singleton_method

        record_external_singleton_call(node, inventory_state)
      end

      def singleton_eval_block?(node)
        return false unless node.block
        return true if [:instance_eval, :instance_exec].include?(node.name)

        [:class_eval, :class_exec, :module_eval, :module_exec].include?(node.name) && node.receiver && !node.receiver.is_a?(Prism::SelfNode)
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
        return unless [:class_eval, :class_exec, :module_eval, :module_exec, :instance_eval, :instance_exec, :eval].include?(node.name)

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

      def record_method_changes(node, scope, inventory_state, singleton_context)
        table = singleton_context ? inventory_state[:singleton_definitions] : inventory_state[:definitions]
        args = node.arguments&.arguments || []
        case node.name
        when :alias_method, :define_method
          table[[scope, literal_method_name(args.first)]] += 1
        when :define_singleton_method
          record_define_singleton_method(args, scope, inventory_state, singleton_context)
        when :module_function
          record_module_function_change(args, scope, inventory_state, singleton_context)
        when :remove_method, :undef_method, :attr_reader, :attr_writer, :attr_accessor, :attr
          record_accessor_or_removal(node.name, args, scope, table)
        end
      end

      def record_define_singleton_method(args, scope, inventory_state, singleton_context)
        return if singleton_context

        name = literal_name_string(args.first)
        return inventory_state[:singleton_definitions][[scope, name.to_sym]] += 1 if name && name.valid_encoding?

        inventory_state[:singleton_invalid_scopes][scope] = true
      end

      def record_module_function_change(args, scope, inventory_state, singleton_context)
        return if singleton_context
        return inventory_state[:singleton_invalid_scopes][scope] = true if args.empty?

        args.each { |arg| record_module_function_arg(arg, scope, inventory_state) }
      end

      def record_module_function_arg(arg, scope, inventory_state)
        return inventory_state[:singleton_definitions][[scope, arg.name]] += 1 if arg.is_a?(Prism::DefNode)

        name = literal_name_string(arg)
        return inventory_state[:singleton_definitions][[scope, name.to_sym]] += 1 if name && name.valid_encoding?

        inventory_state[:singleton_invalid_scopes][scope] = true
      end

      def record_accessor_or_removal(call_name, args, scope, table)
        args.each do |argument|
          name = literal_method_name(argument)
          table[[scope, name]] += 1 unless call_name == :attr_writer
          table[[scope, :"#{name}="]] += 1 if [:attr_writer, :attr_accessor].include?(call_name)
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

      def walk(statements, scope, container_id, ambiguous_nesting, results, specs, inventory_state, constants_state)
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
            walk(node.body, child_scope, node.object_id, ambiguous_nesting || compact_path, results, specs, inventory_state, constants_state)
          elsif self_singleton_class?(node)
            walk_singleton_class(node.body, scope, container_id, ambiguous_nesting, enabled, results, specs, inventory_state, constants_state)
          elsif invariant_declaration?(node)
            report_nested(node.block, scope, results)
          elsif runtime_only_contract_node?(node)
            verify_runtime_only_contract_node(nodes, index, node, scope, results)
          elsif contract_declaration?(node)
            collect_contract_spec(nodes, index, node, scope, container_id, ambiguous_nesting, enabled, false, results, specs, inventory_state)
          else
            report_nested(node, scope, results)
          end
        end
      end

      def self_singleton_class?(node)
        node.is_a?(Prism::SingletonClassNode) && node.expression.is_a?(Prism::SelfNode)
      end

      def walk_singleton_class(statements, scope, container_id, ambiguous_nesting, parent_enabled, results, specs, inventory_state, constants_state)
        return report_nested(statements, scope, results) unless statements.nil? || statements.is_a?(Prism::StatementsNode)

        nodes = statements&.body || []
        enabled = parent_enabled
        nodes.each_with_index do |node, index|
          if trustmark_extension?(node)
            enabled = true
            next
          end
          if invariant_declaration?(node)
            report_nested(node.block, scope, results)
          elsif runtime_only_contract_node?(node)
            verify_runtime_only_contract_node(nodes, index, node, scope, results)
          elsif contract_declaration?(node)
            collect_contract_spec(nodes, index, node, scope, container_id, ambiguous_nesting, enabled, true, results, specs, inventory_state)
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

      def collect_contract_spec(nodes, index, node, scope, container_id, ambiguous_nesting, enabled, in_singleton_class, results, specs, inventory_state)
        method = nodes[contracted_method_index(nodes, index)]
        unless method.is_a?(Prism::DefNode)
          results << Result.new(scope.join("::"), node.location.start_line, :unsupported, "contract must immediately precede a method")
          return
        end

        singleton = in_singleton_class || !method.receiver.nil?
        separator = singleton ? "." : "#"
        name = "#{scope.join('::')}#{separator}#{method.name}"
        return results << Result.new(name, method.location.start_line, :unsupported, "nested singleton methods inside class << self are unsupported") if in_singleton_class && method.receiver
        return results << Result.new(name, method.location.start_line, :unsupported, "class methods must use def self.name or class << self") if !in_singleton_class && method.receiver && !method.receiver.is_a?(Prism::SelfNode)
        return results << Result.new(name, method.location.start_line, :unsupported, "requires preceding extend Trustmark in the same lexical scope") unless enabled
        return results << Result.new(name, method.location.start_line, :unsupported, "duplicate method declaration") if duplicate_method_declaration?(scope, method.name, singleton, inventory_state)

        method_index = nodes.index(method)
        return results << Result.new(name, method.location.start_line, :unsupported, "sig layout is not a recognized contract declaration") unless canonical_declaration_window?(nodes, index, method_index)

        slot = results.length
        results << nil
        specs << MethodSpec.new(
          slot: slot, name: name, line: method.location.start_line,
          declaration: node, method: method, nodes: nodes, contract_index: index,
          scope: scope, container_id: container_id, ambiguous_nesting: ambiguous_nesting,
          singleton: singleton
        )
      end

      def duplicate_method_declaration?(scope, method_name, singleton, inventory_state)
        return inventory_state[:definitions][[scope, method_name]] != 1 unless singleton

        inventory_state[:singleton_invalid_all] ||
          inventory_state[:singleton_invalid_names][method_name] ||
          inventory_state[:singleton_invalid_scopes][scope] ||
          inventory_state[:singleton_definitions][[scope, method_name]] != 1
      end

      def verify_specs(specs, results, constants_state)
        fn_counter = [0]
        specs.group_by { |spec| [spec.container_id, spec.singleton] }.each_value do |group|
          verify_spec_group(group, results, constants_state, fn_counter)
        end
      end

      def verify_spec_group(group, results, constants_state, fn_counter)
        by_name = group.each_with_object({}) { |spec, map| map[spec.method.name] = spec }
        deps = group.each_with_object({}) { |spec, map| map[spec.method.name] = helper_dependencies(spec, by_name) }
        order, cyclic = topological_order(group, deps)
        cyclic.each do |spec|
          results[spec.slot] = Result.new(spec.name, spec.line, :unsupported, "recursive or cyclic helper call is unsupported")
        end
        proved_helpers = {}
        order.each do |spec|
          verify_grouped_spec(spec, deps[spec.method.name], proved_helpers, results, constants_state, fn_counter)
        end
      end

      def verify_grouped_spec(spec, spec_deps, proved_helpers, results, constants_state, fn_counter)
        missing = spec_deps.find { |dep_name| !proved_helpers.key?(dep_name) }
        return results[spec.slot] = Result.new(spec.name, spec.line, :unsupported, "called helper #{missing} is not proved") if missing

        lexical_constants = resolve_lexical_constants(spec.scope, spec.container_id, spec.ambiguous_nesting, constants_state)
        result, compiled = verify(spec, lexical_constants, proved_helpers, fn_counter)
        results[spec.slot] = result
        return unless compiled && !spec.container_id.nil? && !spec.ambiguous_nesting && !scope_rebound?(spec.scope, constants_state)

        proved_helpers[spec.method.name] = compiled
      end

      def helper_dependencies(spec, by_name)
        called = []
        collect_bare_call_names(spec.method.body, called)
        collect_contract_predicate_calls(spec.declaration.block, called)
        called.uniq.select { |name| by_name.key?(name) }
      end

      def collect_contract_predicate_calls(block, called)
        return unless block.is_a?(Prism::BlockNode)

        (block.body&.body || []).each do |field|
          next unless field.is_a?(Prism::CallNode) && !field.receiver && [:requires, :ensures].include?(field.name)
          next unless field.block.is_a?(Prism::BlockNode)

          collect_bare_call_names(field.block.body, called)
        end
      end

      def collect_bare_call_names(node, called)
        return unless node

        if node.is_a?(Prism::CallNode) && (node.receiver.nil? || node.receiver.is_a?(Prism::SelfNode)) && !node.block && !node.safe_navigation?
          called << node.name
        end
        node.compact_child_nodes.each { |child| collect_bare_call_names(child, called) }
      end

      def topological_order(group, deps)
        state = {}
        order = []
        cyclic = []
        group.each do |spec|
          visit_spec_dfs(spec, group, deps, state, order, cyclic)
        end
        [order, cyclic]
      end

      def visit_spec_dfs(spec, group, deps, state, order, cyclic)
        name = spec.method.name
        return state[name] == :cyclic if state.key?(name)

        state[name] = :visiting
        has_cycle = false
        deps[name].each do |dep_name|
          dep_spec = group.find { |candidate| candidate.method.name == dep_name }
          next unless dep_spec

          dep_cycle = state[dep_name] == :visiting || visit_spec_dfs(dep_spec, group, deps, state, order, cyclic)
          has_cycle ||= dep_cycle
        end
        state[name] = has_cycle ? :cyclic : :visited
        cyclic << spec if has_cycle
        order << spec unless has_cycle
        has_cycle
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
        types.any? && types.all? { |type| type == "Integer" || type == "T::Boolean" }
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

      def verify(spec, lexical_constants = {}, proved_helpers = {}, fn_counter = [0])
        name = spec.name
        line = spec.line
        declaration = spec.declaration
        method = spec.method
        reject_runtime_divergent_sig!(spec.nodes, spec.contract_index, method)
        reject!("contract must contain a regular block") unless declaration.block.is_a?(Prism::BlockNode) && !declaration.arguments && !declaration.block.parameters
        clauses = parse_contract_clauses(declaration)
        input_types = parse_inputs_clause(clauses)
        return_sort = parse_returns_clause(clauses)
        verify_sig_sort_alignment!(spec.nodes, spec.contract_index, method, input_types, return_sort)
        method_params = extract_method_parameters(method.parameters, input_types)
        parameters = method_params.map(&:name)
        variables = method_params.each_with_index.map { |param, i| Term.new(param.sort, "a#{i}") }
        environment = parameters.zip(variables).to_h
        counter = [0]
        used_helpers = {}

        preconditions = []
        pre_obligation_groups = []
        clauses[:requires].each do |clause|
          obs = []
          ctx = CompileContext.new(constants: lexical_constants, obligations: obs, counter: counter, helpers: proved_helpers, used_helpers: used_helpers)
          pre_term = predicate(clause, method_params, variables, false, nil, ctx)
          pre_obligation_groups << [preconditions.dup, obs]
          preconditions << pre_term
        end

        body_obligations = []
        body_ctx = CompileContext.new(constants: lexical_constants, obligations: body_obligations, counter: counter, helpers: proved_helpers, used_helpers: used_helpers)
        body = @expressions.typed(@expressions.compile(method.body, environment, body_ctx), return_sort)

        result_var = Term.new(return_sort, "__result")
        post_obligations = []
        post_ctx = CompileContext.new(constants: lexical_constants, obligations: post_obligations, counter: counter, helpers: proved_helpers, used_helpers: used_helpers)
        postconditions = clauses[:ensures].map { |clause| predicate(clause, method_params, variables, true, result_var, post_ctx) }

        pre = conjunction(preconditions)
        post = conjunction(postconditions)
        base_prefix = build_smt_prefix(variables, used_helpers)
        prefix = base_prefix + ["(assert #{pre})"]

        feasibility, detail = solve(prefix)
        return [Result.new(name, line, :vacuous, "preconditions are unsatisfiable"), nil] if feasibility == "unsat"
        return [Result.new(name, line, :unknown, "precondition feasibility: #{detail}"), nil] unless feasibility == "sat"

        pre_obligation_groups.each do |preceding, obs|
          next if obs.empty?

          failure = verify_obligations(name, line, base_prefix + ["(assert #{conjunction(preceding)})"], obs, parameters, variables)
          return [failure, nil] if failure
        end

        body_failure = verify_obligations(name, line, prefix, body_obligations, parameters, variables)
        return [body_failure, nil] if body_failure

        with_result = prefix + ["(declare-const __result #{SMT_SORTS.fetch(return_sort)})", "(assert (= __result #{body.text}))"]
        post_failure = verify_obligations(name, line, with_result, post_obligations, parameters, variables)
        return [post_failure, nil] if post_failure

        status, detail = solve(with_result + ["(assert (not #{post}))"])
        finish_verification(name, line, status, detail, with_result, post, parameters, variables, method_params, return_sort, pre, body, used_helpers, fn_counter)
      rescue Unsupported => error
        [Result.new(name, line, :unsupported, error.message), nil]
      rescue SystemCallError, IOError => error
        [Result.new(name, line, :unknown, "Z3 unavailable or failed: #{error.class}"), nil]
      end

      def finish_verification(name, line, status, detail, with_result, post, parameters, variables, method_params, return_sort, pre, body, used_helpers, fn_counter)
        case status
        when "unsat"
          compiled = build_compiled_helper(name, method_params, variables, return_sort, pre, body, used_helpers, fn_counter)
          [Result.new(name, line, :proved, proved_detail(method_params, return_sort)), compiled]
        when "sat"
          _, model = solve(with_result + ["(assert (not #{post}))"], variables: variables)
          [Result.new(name, line, :counterexample, format_counterexample(parameters, variables, model)), nil]
        else
          [Result.new(name, line, :unknown, detail), nil]
        end
      end

      def proved_detail(method_params, return_sort)
        all_int = return_sort == :int && method_params.all? { |param| param.sort == :int }
        return "no counterexample in the supported Integer model" if all_int

        "no counterexample in the supported Integer/Boolean model"
      end

      def build_smt_prefix(variables, used_helpers)
        prefix = ["(set-option :timeout #{@timeout_ms})", "(set-option :produce-models true)", "(set-logic QF_NIA)"]
        prefix += collect_helper_define_funs(used_helpers)
        prefix + variables.map { |variable| "(declare-const #{variable.text} #{SMT_SORTS.fetch(variable.sort)})" }
      end

      def collect_helper_define_funs(used_helpers)
        seen = {}
        ordered = []
        used_helpers.each_value do |helper|
          helper.define_funs.each do |defn|
            next if seen[defn]

            seen[defn] = true
            ordered << defn
          end
        end
        ordered
      end

      def build_compiled_helper(full_name, method_params, variables, return_sort, pre, body, used_helpers, fn_counter)
        index = fn_counter[0]
        fn_counter[0] = index + 1
        fn_name = "__fn_#{index}"
        pre_fn_name = "__fn_#{index}_pre"
        sig_params = variables.map { |v| "(#{v.text} #{SMT_SORTS.fetch(v.sort)})" }.join(" ")
        pre_def = "(define-fun #{pre_fn_name} (#{sig_params}) Bool #{pre})"
        body_def = "(define-fun #{fn_name} (#{sig_params}) #{SMT_SORTS.fetch(return_sort)} #{body.text})"
        define_funs = collect_helper_define_funs(used_helpers) + [pre_def, body_def]
        short_name = full_name.split(/[#.]/).last.to_sym
        CompiledHelper.new(
          name: short_name, fn_name: fn_name, pre_fn_name: pre_fn_name,
          params: method_params, return_sort: return_sort, define_funs: define_funs
        )
      end

      def parse_contract_clauses(declaration)
        fields = declaration.block.body&.body || []
        reject!("empty declaration") if fields.empty?
        clauses = Hash.new { |h, k| h[k] = [] }
        fields.each do |field|
          reject!("contract cannot be both pure and runtime_only") if bare_clause?(field, :runtime_only)
          reject!("unsupported contract declaration") unless field.is_a?(Prism::CallNode) && !field.receiver && [:inputs, :returns, :requires, :ensures, :pure].include?(field.name)
          clauses[field.name] << field
        end
        pure = single(clauses, :pure)
        reject!("pure must be a bare declaration") if pure.arguments || pure.block
        reject!("at least one ensures clause is required") if clauses[:ensures].empty?
        clauses
      end

      def parse_inputs_clause(clauses)
        inputs = single(clauses, :inputs)
        hash = inputs.arguments&.arguments
        reject!("inputs must declare Integer or Trustmark::Boolean arguments") unless !inputs.block && hash&.length == 1 && hash.first.is_a?(Prism::KeywordHashNode)

        hash.first.elements.map do |entry|
          sort = entry.is_a?(Prism::AssocNode) && entry.key.is_a?(Prism::SymbolNode) ? modeled_type(entry.value) : nil
          reject!("only named Integer or Trustmark::Boolean inputs supported") unless sort
          [entry.key.unescaped.to_sym, sort]
        end
      end

      def parse_returns_clause(clauses)
        returns = single(clauses, :returns)
        args = returns.arguments&.arguments
        sort = !returns.block && args&.length == 1 ? modeled_type(args.first) : nil
        reject!("returns Integer or Trustmark::Boolean required") unless sort
        sort
      end

      def modeled_type(node)
        return :int if node.is_a?(Prism::ConstantReadNode) && node.name == :Integer
        return :bool if boolean_type?(node)

        nil
      end

      def boolean_type?(node)
        node.is_a?(Prism::ConstantPathNode) && node.name == :Boolean && trustmark_const_node?(node.parent)
      end

      def trustmark_const_node?(node)
        return true if node.is_a?(Prism::ConstantReadNode) && node.name == :Trustmark

        node.is_a?(Prism::ConstantPathNode) && node.parent.nil? && node.name == :Trustmark
      end

      def verify_sig_sort_alignment!(nodes, contract_index, method, input_types, return_sort)
        sig_node = find_window_sig(nodes, contract_index, method)
        return unless sig_node

        sig_params, sig_return = extract_sig_sorts(sig_node.block)
        reject!("sig return type does not match contract returns") unless sig_return == return_sort
        reject!("sig parameter types do not match contract inputs") unless sig_params == input_types.to_h
      end

      def find_window_sig(nodes, contract_index, method)
        return nil unless contract_index

        method_index = nodes.index(method)
        return nil unless method_index

        between = nodes[(contract_index + 1)...method_index].select { |n| sorbet_sig?(n) }
        return between.first unless between.empty?

        cursor = contract_index - 1
        while cursor >= 0 && !method_definition?(nodes[cursor])
          return nodes[cursor] if sorbet_sig?(nodes[cursor])
          cursor -= 1
        end
        nil
      end

      def extract_sig_sorts(node)
        params = {}
        ret = nil
        collect_sig_sorts(node, params) { |sort| ret = sort }
        [params, ret]
      end

      def collect_sig_sorts(node, params, &on_return)
        return unless node

        record_sig_call_sorts(node, params, &on_return) if node.is_a?(Prism::CallNode)
        node.compact_child_nodes.each { |child| collect_sig_sorts(child, params, &on_return) }
      end

      def record_sig_call_sorts(node, params)
        args = node.arguments&.arguments || []
        return yield(sig_sort_name(args.first)) if node.name == :returns && args.length == 1
        return unless node.name == :params && args.length == 1 && args.first.is_a?(Prism::KeywordHashNode)

        args.first.elements.each do |element|
          next unless element.is_a?(Prism::AssocNode) && element.key.is_a?(Prism::SymbolNode)

          params[element.key.unescaped.to_sym] = sig_sort_name(element.value)
        end
      end

      def sig_sort_name(node)
        return :int if node.slice == "Integer"
        return :bool if node.slice == "T::Boolean"

        nil
      end

      def extract_method_parameters(parameters, input_types)
        reject!("method parameters do not match inputs") unless parameters
        reject!("rest, post-required, keyword-rest, and block parameters are unsupported for proof") if parameters.rest || !parameters.posts.empty? || parameters.keyword_rest || parameters.block
        reject!("destructuring not supported") unless parameters.requireds.all? { |p| p.is_a?(Prism::RequiredParameterNode) }

        req_keywords = parameters.keywords.select { |p| p.is_a?(Prism::RequiredKeywordParameterNode) }
        opt_keywords = parameters.keywords.select { |p| p.is_a?(Prism::OptionalKeywordParameterNode) }
        raw_params = parameters.requireds + parameters.optionals + req_keywords + opt_keywords
        names = raw_params.map(&:name)
        reject!("duplicate parameter names are not supported") unless names.uniq == names
        reject!("inputs must match method parameter names/order") unless names == input_types.map(&:first)

        sort_map = input_types.to_h
        raw_params.map { |param| build_method_param(param, sort_map.fetch(param.name)) }
      end

      def build_method_param(param, sort)
        case param
        when Prism::RequiredParameterNode
          Param.new(kind: :req, name: param.name, sort: sort, default_term: nil)
        when Prism::OptionalParameterNode
          Param.new(kind: :opt, name: param.name, sort: sort, default_term: literal_default_term(param.value, sort))
        when Prism::RequiredKeywordParameterNode
          Param.new(kind: :keyreq, name: param.name, sort: sort, default_term: nil)
        when Prism::OptionalKeywordParameterNode
          Param.new(kind: :key, name: param.name, sort: sort, default_term: literal_default_term(param.value, sort))
        else
          reject!("unsupported parameter shape")
        end
      end

      def literal_default_term(node, sort)
        return literal_bool_default_term(node) if sort == :bool

        value = literal_int_default_value(node)
        reject!("default value must be a literal Integer") if value.nil?

        magnitude = integer_magnitude(value)
        Term.new(:int, value.negative? ? "(- #{magnitude})" : magnitude.to_s)
      end

      def literal_int_default_value(node)
        return node.value if node.is_a?(Prism::IntegerNode)
        return nil unless node.is_a?(Prism::CallNode) && [:-@, :+@].include?(node.name) && node.call_operator_loc.nil?
        return nil unless node.receiver.is_a?(Prism::IntegerNode) && !node.receiver.slice.start_with?("-", "+")
        return nil if node.arguments || node.block || node.safe_navigation?

        node.name == :-@ ? -node.receiver.value : node.receiver.value
      end

      def literal_bool_default_term(node)
        return Term.new(:bool, "true") if node.is_a?(Prism::TrueNode)
        return Term.new(:bool, "false") if node.is_a?(Prism::FalseNode)

        reject!("default value must be a literal Boolean")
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

      def predicate(clause, method_params, variables, is_postcondition, result_var, context)
        block = clause.block
        reject!("predicate must be a block") unless !clause.arguments && block.is_a?(Prism::BlockNode)
        params = block.parameters
        reject!("predicate must use explicit parameters") unless params.is_a?(Prism::BlockParametersNode) && params.locals.empty?

        env = bind_predicate_parameters(params.parameters, method_params, variables, is_postcondition, result_var)
        @expressions.typed(@expressions.compile(block.body, env, context), :bool).text
      end

      def bind_predicate_parameters(pred_params, method_params, variables, is_postcondition, result_var)
        reject!("predicate must use explicit parameters") unless pred_params
        return bind_positional_predicate(pred_params, variables, is_postcondition, result_var) if pred_params.keywords.empty?

        bind_keyword_predicate(pred_params, method_params, variables, is_postcondition, result_var)
      end

      def bind_positional_predicate(pred_params, variables, is_postcondition, result_var)
        names = parameter_names(pred_params)
        values = is_postcondition ? variables + [result_var] : variables
        reject!("predicate argument count mismatch") unless names.length == values.length
        names.zip(values).to_h
      end

      def bind_keyword_predicate(pred_params, method_params, variables, is_postcondition, result_var)
        has_method_keywords = method_params.any? { |p| [:keyreq, :key].include?(p.kind) }
        reject!("keyword predicate requires method keyword parameters") unless has_method_keywords
        reject!("predicate defaults, rest, and blocks are unsupported") unless pred_params.optionals.empty? && !pred_params.rest && pred_params.posts.empty? && !pred_params.keyword_rest && !pred_params.block
        reject!("predicate keyword defaults are unsupported") unless pred_params.keywords.all? { |k| k.is_a?(Prism::RequiredKeywordParameterNode) }
        reject!("destructuring not supported") unless pred_params.requireds.all? { |p| p.is_a?(Prism::RequiredParameterNode) }

        pos_names = pred_params.requireds.map(&:name)
        key_names = pred_params.keywords.map(&:name)
        all_names = pos_names + key_names
        reject!("duplicate predicate parameter names") unless all_names.uniq == all_names
        return bind_all_keyword_predicate(key_names, method_params, variables, is_postcondition, result_var) if pos_names.empty?

        bind_mixed_keyword_predicate(pos_names, key_names, method_params, variables, is_postcondition, result_var)
      end

      def bind_all_keyword_predicate(key_names, method_params, variables, is_postcondition, result_var)
        reject!("keyword postcondition cannot be used when a parameter is named :result") if is_postcondition && method_params.any? { |p| p.name == :result }
        expected_keys = method_params.map(&:name)
        expected_keys += [:result] if is_postcondition
        reject!("predicate keyword mismatch") unless key_names == expected_keys
        env = method_params.map(&:name).zip(variables).to_h
        env[:result] = result_var if is_postcondition
        env
      end

      def bind_mixed_keyword_predicate(pos_names, key_names, method_params, variables, is_postcondition, result_var)
        reject!("keyword postcondition cannot be used when a parameter is named :result") if is_postcondition && method_params.any? { |p| p.name == :result }
        positional_pairs = method_params.zip(variables).select { |p, _| [:req, :opt].include?(p.kind) }
        keyword_pairs = method_params.zip(variables).select { |p, _| [:keyreq, :key].include?(p.kind) }
        expected_pos_names = positional_pairs.map { |p, _| p.name }
        expected_kw_names = keyword_pairs.map { |p, _| p.name }
        expected_kw_names += [:result] if is_postcondition
        reject!("predicate positional name mismatch") unless pos_names == expected_pos_names
        reject!("predicate keyword mismatch") unless key_names == expected_kw_names

        env = pos_names.zip(positional_pairs.map(&:last)).to_h
        kw_env = keyword_pairs.to_h { |p, v| [p.name, v] }
        kw_env[:result] = result_var if is_postcondition
        env.merge(kw_env)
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
