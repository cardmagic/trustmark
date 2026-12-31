# frozen_string_literal: true

require_relative "../verifier"

module Trustmark
  module Verifier
    Mutant = Data.define(:description, :source)
    MutationReport = Data.define(
      :name, :line, :killed, :obligation_killed, :survived, :inconclusive,
      :total, :status, :detail
    )

    # Generate deterministic AST mutations for Z3-proved method bodies and check
    # whether each contract's postconditions kill at least one mutant.
    class Mutator
      BINARY_MUTATIONS = {
        :+ => ["-"],
        :- => ["+"],
        :* => ["+"],
        :/ => ["*"],
        :% => ["/", "+"],
        :< => ["<=", ">="],
        :<= => ["<", ">"],
        :> => [">=", "<="],
        :>= => [">", "<"],
        :== => ["!="],
        :!= => ["=="]
      }.freeze

      UNARY_PREDICATE_MUTATIONS = {
        zero?: "positive?",
        positive?: "negative?",
        negative?: "positive?"
      }.freeze

      LOGICAL_MUTATIONS = {
        "&&" => " || ",
        "and" => " or ",
        "||" => " && ",
        "or" => " and "
      }.freeze

      def initialize(check: Check.new)
        @check = check
      end

      def file(path, results = nil)
        source(File.read(path), results)
      end

      def source(text, results = nil)
        verified = results || @check.source(text)
        specs = @check.inspect_specs(text)
        verified.select { |result| result.status == :proved }.map do |result|
          analyze_proved_result(text, result, specs)
        end
      end

      def generate_mutants(text, spec)
        body = spec.method.body
        return [] unless body

        edits = []
        collect_final_expression_edits(body, @check.spec_return_sort(spec), edits)
        collect_ast_edits(body, edits)
        build_unique_mutants(text, edits)
      end

      private

      def analyze_proved_result(text, result, specs)
        spec = find_spec(specs, result)
        return unknown_report(result, "proved method definition not found for mutation") unless spec

        mutants = generate_mutants(text, spec)
        return unknown_report(result, "no mutants generated") if mutants.empty?

        counts = evaluate_mutants(mutants, spec)
        build_report(result, counts, mutants.length)
      end

      def find_spec(specs, result)
        exact = specs.find { |spec| spec.name == result.name && spec.line == result.line }
        return exact if exact

        specs.find { |spec| spec.name == result.name }
      end

      def evaluate_mutants(mutants, spec)
        counts = { killed: 0, obligation_killed: 0, survived: 0, inconclusive: 0 }
        mutants.each do |mutant|
          outcome = @check.verify_target(mutant.source, spec.name, spec.line)
          counts[classify_outcome(outcome)] += 1
        end
        counts
      end

      def classify_outcome(result)
        return :survived if result.status == :proved
        return :inconclusive unless result.status == :counterexample
        return :obligation_killed if obligation_counterexample?(result.detail)

        :killed
      end

      def obligation_counterexample?(detail)
        OBLIGATION_MESSAGES.values.any? { |prefix| detail.start_with?("#{prefix}:") }
      end

      def build_report(result, counts, total)
        status = report_status(counts)
        MutationReport.new(
          name: result.name,
          line: result.line,
          killed: counts[:killed],
          obligation_killed: counts[:obligation_killed],
          survived: counts[:survived],
          inconclusive: counts[:inconclusive],
          total: total,
          status: status,
          detail: format_detail(status, counts, total)
        )
      end

      def report_status(counts)
        return :killed if counts[:killed].positive?
        return :weak if counts[:survived].positive? || counts[:obligation_killed].positive?

        :unknown
      end

      def format_detail(status, counts, total)
        extras = detail_extras(counts)
        suffix = extras.empty? ? "" : " (#{extras.join(', ')})"
        return "#{counts[:killed]}/#{total} mutants killed#{suffix}" if status == :killed
        return "0/#{total} mutants killed by ensures#{suffix}" if status == :weak

        "0/#{total} mutants killed (all inconclusive)"
      end

      def detail_extras(counts)
        extras = []
        extras << "#{counts[:survived]} survived" if counts[:survived].positive?
        extras << "#{counts[:obligation_killed]} obligation-only" if counts[:obligation_killed].positive?
        extras << "#{counts[:inconclusive]} inconclusive" if counts[:inconclusive].positive?
        extras
      end

      def unknown_report(result, detail)
        MutationReport.new(
          name: result.name, line: result.line,
          killed: 0, obligation_killed: 0, survived: 0, inconclusive: 0, total: 0,
          status: :unknown, detail: detail
        )
      end

      def collect_final_expression_edits(body, return_sort, edits)
        expr = body.is_a?(Prism::StatementsNode) ? body.body.last : body
        return unless expr

        slice = expr.location.slice
        loc = expr.location
        return collect_int_return_edits(loc, slice, edits) if return_sort == :int
        return collect_bool_return_edits(loc, slice, edits) if return_sort == :bool
      end

      def collect_int_return_edits(loc, slice, edits)
        edits << [loc.start_offset, loc.end_offset, "((#{slice}) + 1)", "perturb return +1"]
        edits << [loc.start_offset, loc.end_offset, "((#{slice}) - 1)", "perturb return -1"]
        edits << [loc.start_offset, loc.end_offset, "(-(#{slice}))", "negate return"]
      end

      def collect_bool_return_edits(loc, slice, edits)
        edits << [loc.start_offset, loc.end_offset, "(!(#{slice}))", "negate boolean return"]
        edits << [loc.start_offset, loc.end_offset, "true", "replace return with true"]
        edits << [loc.start_offset, loc.end_offset, "false", "replace return with false"]
      end

      def collect_ast_edits(node, edits)
        return unless node

        case node
        when Prism::CallNode
          collect_call_edits(node, edits)
        when Prism::AndNode, Prism::OrNode
          collect_logical_edit(node, LOGICAL_MUTATIONS.fetch(node.operator), edits)
        when Prism::IfNode
          collect_if_edit(node, edits)
        when Prism::IntegerNode
          collect_integer_edits(node, edits)
        when Prism::TrueNode
          edits << [node.location.start_offset, node.location.end_offset, "false", "true -> false"]
        when Prism::FalseNode
          edits << [node.location.start_offset, node.location.end_offset, "true", "false -> true"]
        end

        node.compact_child_nodes.each { |child| collect_ast_edits(child, edits) }
      end

      def collect_call_edits(node, edits)
        return if node.receiver.nil? || node.receiver.is_a?(Prism::SelfNode)

        args = node.arguments&.arguments || []
        return collect_unary_call_edits(node, edits) if args.empty?
        return collect_binary_call_edits(node, edits) if args.length == 1
      end

      def collect_unary_call_edits(node, edits)
        return edits << [node.location.start_offset, node.location.end_offset, "(#{node.receiver.location.slice})", "drop #{node.name}"] if [:-@, :"!", :abs].include?(node.name)

        replacement = UNARY_PREDICATE_MUTATIONS[node.name]
        return unless replacement && node.message_loc

        edits << [node.message_loc.start_offset, node.message_loc.end_offset, replacement, "#{node.name} -> #{replacement}"]
      end

      def collect_binary_call_edits(node, edits)
        replacements = BINARY_MUTATIONS[node.name]
        return unless replacements && node.message_loc

        replacements.each do |op|
          text = node.call_operator_loc ? op : " #{op} "
          edits << [node.message_loc.start_offset, node.message_loc.end_offset, text, "#{node.name} -> #{op}"]
        end
      end

      def collect_logical_edit(node, replacement, edits)
        loc = node.operator_loc
        edits << [loc.start_offset, loc.end_offset, replacement, "#{node.operator} -> #{replacement.strip}"]
      end

      def collect_if_edit(node, edits)
        loc = node.predicate.location
        edits << [loc.start_offset, loc.end_offset, "(!(#{loc.slice}))", "negate branch condition"]
      end

      def collect_integer_edits(node, edits)
        loc = node.location
        edits << [loc.start_offset, loc.end_offset, format_int(node.value + 1), "#{node.value} -> #{node.value + 1}"]
        edits << [loc.start_offset, loc.end_offset, format_int(node.value - 1), "#{node.value} -> #{node.value - 1}"]
      end

      def format_int(value)
        value.negative? ? "(#{value})" : value.to_s
      end

      def build_unique_mutants(text, edits)
        seen = { text => true }
        mutants = []
        edits.each do |start_offset, end_offset, replacement, description|
          mutated = splice_bytes(text, start_offset, end_offset, replacement)
          next if seen.key?(mutated)

          seen[mutated] = true
          mutants << Mutant.new(description: description, source: mutated)
        end
        mutants
      end

      def splice_bytes(text, start_offset, end_offset, replacement)
        encoding = text.encoding
        bytes = text.b
        prefix = bytes.byteslice(0, start_offset)
        suffix = bytes.byteslice(end_offset, bytes.bytesize - end_offset)
        "#{prefix}#{replacement.b}#{suffix}".force_encoding(encoding)
      end
    end
  end
end
