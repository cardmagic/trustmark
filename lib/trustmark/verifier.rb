# frozen_string_literal: true

require "prism"
require "open3"

module Trustmark
  # Translate a deliberately tiny, typed Ruby subset to SMT-LIB; Z3 solves the
  # proof obligation. No source files are loaded, evaluated, or executed.
  module Verifier
    class Unsupported < StandardError; end
    Term = Data.define(:sort, :text)
    Result = Data.define(:name, :line, :status, :detail)

    class Expressions
      def compile(node, env)
        case node
        when Prism::StatementsNode
          reject!("expected one expression") unless node.body.length == 1
          compile(node.body.first, env)
        when Prism::ParenthesesNode
          compile(node.body, env)
        when Prism::IntegerNode
          value = node.value
          Term.new(:int, value.negative? ? "(- #{-value})" : value.to_s)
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
      def initialize(z3: "z3", timeout_ms: 2_000)
        @z3 = z3
        @timeout_ms = Integer(timeout_ms)
        raise ArgumentError, "timeout must be positive" unless @timeout_ms.positive?
        @expressions = Expressions.new
      end

      def file(path)
        source(File.read(path))
      end

      def source(text)
        parsed = Prism.parse(text)
        return [Result.new("<source>", 1, :unsupported, "invalid Ruby syntax")] unless parsed.success?
        results = []
        walk(parsed.value.statements, [], results)
        results.empty? ? [Result.new("<source>", 1, :unsupported, "no contracts found")] : results
      end

      private

      def walk(statements, scope, results)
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
            walk(node.body, scope + [node.constant_path.slice], results)
          elsif node.is_a?(Prism::CallNode) && !node.receiver && node.name == :contract
            method = nodes[index + 1]
            if method.is_a?(Prism::DefNode)
              name = (scope + [method.name]).join("#")
              duplicate = nodes.count { |item| item.is_a?(Prism::DefNode) && item.name == method.name } != 1
              results << if !enabled
                Result.new(name, method.location.start_line, :unsupported, "requires preceding extend Trustmark in the same lexical scope")
              elsif duplicate
                Result.new(name, method.location.start_line, :unsupported, "duplicate method declaration")
              else
                verify(name, node, method)
              end
            else
              results << Result.new(scope.join("::"), node.location.start_line, :unsupported, "contract must immediately precede a method")
            end
          else
            report_nested(node, scope, results)
          end
        end
      end

      def trustmark_extension?(node)
        return false unless node.is_a?(Prism::CallNode) && !node.receiver && node.name == :extend && !node.block
        args = node.arguments&.arguments
        args&.length == 1 && args.first.is_a?(Prism::ConstantReadNode) && args.first.name == :Trustmark
      end

      def report_nested(node, scope, results)
        return unless node
        if node.is_a?(Prism::CallNode) && node.name == :contract
          results << Result.new(scope.join("::"), node.location.start_line, :unsupported, "dynamic or nested contract declaration")
        end
        node.compact_child_nodes.each { |child| report_nested(child, scope, results) }
      end

      def verify(name, declaration, method)
        line = method.location.start_line
        reject!("singleton methods are not supported") if method.receiver
        reject!("contract must contain a regular block") unless declaration.block.is_a?(Prism::BlockNode) && !declaration.arguments && !declaration.block.parameters
        parameters = parameter_names(method.parameters)
        fields = declaration.block.body&.body || []
        reject!("empty declaration") if fields.empty?
        clauses = Hash.new { |h, k| h[k] = [] }
        fields.each do |field|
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
      rescue Errno::ENOENT => error
        Result.new(name, line, :unknown, "Z3 unavailable: #{error.message}")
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

      def parameter_names(parameters)
        return [] unless parameters
        reject!("only required positional parameters supported") unless parameters.optionals.empty? && !parameters.rest && parameters.posts.empty? && parameters.keywords.empty? && !parameters.keyword_rest && !parameters.block
        reject!("destructuring not supported") unless parameters.requireds.all? { |p| p.is_a?(Prism::RequiredParameterNode) }
        parameters.requireds.map(&:name)
      end

      def integer_type?(node)
        node.is_a?(Prism::ConstantReadNode) && node.name == :Integer
      end

      def single(clauses, name)
        reject!("exactly one #{name} declaration required for proof") unless clauses[name].length == 1
        clauses[name].first
      end

      def conjunction(terms)
        terms.empty? ? "true" : terms.length == 1 ? terms.first : "(and #{terms.join(' ')})"
      end

      def solve(prefix, variables: nil)
        query = prefix + ["(check-sat)"]
        query << "(get-value (#{variables.map(&:text).join(' ')}))" if variables && !variables.empty?
        output, error, process = Open3.capture3(@z3, "-in", "-smt2", stdin_data: query.join("\n") + "\n")
        lines = output.lines.map(&:strip)
        status = lines.first
        return ["unknown", (error.empty? ? output : error).strip] unless process.success? && lines.none? { |line| line.start_with?("(error") } && ["sat", "unsat", "unknown"].include?(status)
        [status, lines.drop(1).join(" ").empty? ? status : lines.drop(1).join(" ")]
      end

      def reject!(message) = raise(Unsupported, message)
    end
  end
end
