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
    Result = Data.define(:name, :line, :status, :detail)

    require_relative "verifier/internal_arithmetic"

    class Expressions
      extend Trustmark
      include InternalArithmetic

      def compile(node, env)
        case node
        when Prism::StatementsNode
          reject!("expected one expression") unless node.body.length == 1
          compile(node.body.first, env)
        when Prism::ParenthesesNode
          compile(node.body, env)
        when Prism::IntegerNode
          value = node.value
          magnitude = integer_magnitude(value)
          Term.new(:int, value.negative? ? "(- #{magnitude})" : magnitude.to_s)
        when Prism::TrueNode then Term.new(:bool, "true")
        when Prism::FalseNode then Term.new(:bool, "false")
        when Prism::LocalVariableReadNode
          env.fetch(node.name) { reject!("unbound local #{node.name}") }
        when Prism::AndNode, Prism::OrNode
          operator = node.is_a?(Prism::AndNode) ? "and" : "or"
          left, right = [node.left, node.right].map { |child| typed(compile(child, env), :bool) }
          Term.new(:bool, "(#{operator} #{left.text} #{right.text})")
        when Prism::CallNode
          compile_call(node, env)
        when Prism::IfNode
          condition = typed(compile(node.predicate, env), :bool)
          yes = compile(node.statements, env)
          otherwise = node.subsequent
          reject!("if requires an explicit else") unless otherwise.is_a?(Prism::ElseNode)
          no = typed(compile(otherwise.statements, env), yes.sort)
          Term.new(yes.sort, "(ite #{condition.text} #{yes.text} #{no.text})")
        else
          reject!("unsupported expression #{node&.class || 'empty'}")
        end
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

      def compile_call(node, env)
        reject!("unsupported receiver/block") unless node.receiver && !node.block && !node.safe_navigation?
        receiver = compile(node.receiver, env)
        args = node.arguments&.arguments || []
        if [:"!", :"-@"].include?(node.name)
          reject!("unexpected unary arguments") unless args.empty?
          sort, operator = node.name == :"!" ? [:bool, "not"] : [:int, "-"]
          return Term.new(sort, "(#{operator} #{typed(receiver, sort).text})")
        end

        reject!("unsupported operator #{node.name}") unless args.length == 1
        rhs = compile(args.first, env)
        case node.name
        when :+, :-, :*
          left, right = [receiver, rhs].map { |term| typed(term, :int) }
          Term.new(:int, "(#{node.name} #{left.text} #{right.text})")
        when :<, :<=, :>, :>=
          left, right = [receiver, rhs].map { |term| typed(term, :int) }
          Term.new(:bool, "(#{node.name} #{left.text} #{right.text})")
        when :==, :!=
          typed(rhs, receiver.sort)
          equality = "(= #{receiver.text} #{rhs.text})"
          Term.new(:bool, node.name == :!= ? "(not #{equality})" : equality)
        else
          reject!("unsupported call #{node.name}")
        end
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
        inventory(parsed.value.statements, [], definitions)
        walk(parsed.value.statements, [], results, definitions)
        results.empty? ? [Result.new("<source>", 1, :unsupported, "no contracts found")] : results
      rescue Unsupported => error
        [Result.new("<source>", 1, :unsupported, error.message)]
      end

      private

      # Refuse visible violations of the model assumptions. This deliberately
      # does not promise detection of indirect or cross-file metaprogramming.
      def obvious_model_violation(node)
        return unless node
        names = [:Integer, :Trustmark]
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
      def inventory(node, scope, definitions)
        return unless node
        if node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)
          inventory(node.body, owner_scope(scope, node.constant_path), definitions)
        elsif node.is_a?(Prism::DefNode)
          definitions[[scope, node.name]] += 1 unless node.receiver
        elsif node.is_a?(Prism::AliasMethodNode)
          definitions[[scope, literal_method_name(node.new_name)]] += 1
        elsif node.is_a?(Prism::UndefNode)
          node.names.each { |name| definitions[[scope, literal_method_name(name)]] += 1 }
        else
          if node.is_a?(Prism::CallNode) && (!node.receiver || node.receiver.is_a?(Prism::SelfNode))
            record_method_changes(node, scope, definitions)
          end
          node.compact_child_nodes.each { |child| inventory(child, scope, definitions) }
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

      def walk(statements, scope, results, definitions)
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
            walk(node.body, owner_scope(scope, node.constant_path), results, definitions)
          elsif self_singleton_class?(node)
            walk_singleton_class(node.body, scope, results)
          elsif invariant_declaration?(node)
            report_nested(node.block, scope, results)
          elsif runtime_only_contract_node?(node)
            verify_runtime_only_contract_node(nodes, index, node, scope, results)
          elsif contract_declaration?(node)
            verify_contract_node(nodes, index, node, scope, enabled, results, definitions)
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

      def verify_contract_node(nodes, index, node, scope, enabled, results, definitions)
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

        results << verify(name, node, method, nodes, index)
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

      def verify(name, declaration, method, nodes = [], contract_index = nil)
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
        body = @expressions.typed(@expressions.compile(method.body, environment), :int)
        preconditions = clauses[:requires].map { |clause| predicate(clause, variables) }
        postconditions = clauses[:ensures].map { |clause| predicate(clause, variables + [body]) }
        pre = conjunction(preconditions)
        post = conjunction(postconditions)
        prefix = ["(set-option :timeout #{@timeout_ms})", "(set-option :produce-models true)", "(set-logic QF_NIA)"]
        prefix += variables.map { |variable| "(declare-const #{variable.text} Int)" }
        prefix << "(assert #{pre})"
        feasibility, detail = solve(prefix)
        return Result.new(name, line, :vacuous, "preconditions are unsatisfiable") if feasibility == "unsat"
        return Result.new(name, line, :unknown, "precondition feasibility: #{detail}") unless feasibility == "sat"

        status, detail = solve(prefix + ["(assert (not #{post}))"])
        case status
        when "unsat" then Result.new(name, line, :proved, "no counterexample in the supported Integer model")
        when "sat"
          _, model = solve(prefix + ["(assert (not #{post}))"], variables: variables)
          Result.new(name, line, :counterexample, "#{parameters.zip(variables.map(&:text)).map { |n, v| "#{n}=#{v}" }.join(', ')}; #{model}")
        else
          Result.new(name, line, :unknown, detail)
        end
      rescue Unsupported => error
        Result.new(name, line, :unsupported, error.message)
      rescue SystemCallError, IOError => error
        Result.new(name, line, :unknown, "Z3 unavailable or failed: #{error.class}")
      end

      def predicate(clause, values)
        block = clause.block
        reject!("predicate must be a block") unless !clause.arguments && block.is_a?(Prism::BlockNode)
        params = block.parameters
        reject!("predicate must use explicit positional arguments") unless params.is_a?(Prism::BlockParametersNode) && params.locals.empty?
        names = parameter_names(params.parameters)
        reject!("predicate argument count mismatch") unless names.length == values.length
        @expressions.typed(@expressions.compile(block.body, names.zip(values).to_h), :bool).text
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
