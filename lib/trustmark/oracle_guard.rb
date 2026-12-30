# frozen_string_literal: true

require "json"
require "open3"
require "prism"

module Trustmark
  # Compare merge-base..HEAD in git and fail when a change removes or weakens
  # Trustmark contracts, invariants, proof inventories, property tests, or
  # documented verification limits.
  class OracleGuard
    class GitError < StandardError; end

    OVERRIDE_LABEL = "oracle-guard-override"
    CONTRACT_ROOTS = %w[app lib examples test spec].freeze
    GUARD_FILES = [
      "script/oracle_guard.rb",
      ".github/workflows/oracle-guard.yml"
    ].freeze
    EXCLUDED_TEST_PATHS = [
      %r{\Atest/oracle_guard_test\.rb\z},
      %r{\Atest/fixtures/oracle_guard/},
      %r{\Aspec/oracle_guard_spec\.rb\z},
      %r{\Aspec/fixtures/oracle_guard/}
    ].freeze
    ADR_PATTERNS = [
      %r{\Adocs/adr/},
      %r{\Adocs/decisions/},
      %r{\Adocs/.*adr.*\.md\z}i
    ].freeze
    VERIFICATION_DOCS = %w[
      docs/verification.md
      docs/formal-verification.md
    ].freeze
    CONTRACT_CLAUSES = %i[inputs returns requires ensures pure guard snapshot runtime_only].freeze
    INVARIANT_CLAUSES = %i[check guard].freeze
    VISIBILITY_MODIFIERS = %i[private protected public module_function].freeze
    EVAL_BLOCK_NAMES = %i[class_eval module_eval instance_eval].freeze
    CONSTRUCTOR_NAMES = %w[Class Module].freeze
    IGNORED_AST_KEYS = %i[node_id location opening closing if_keyword then_keyword end_keyword].freeze

    Finding = Data.define(:kind, :detail)

    def self.run(**options)
      new(**options).run
    end

    def initialize(repo: Dir.pwd, base: nil, head: nil, labels: nil, override_label: OVERRIDE_LABEL, out: $stdout, err: $stderr)
      @repo = repo
      @base = base
      @head = head
      @labels = labels
      @override_label = override_label
      @out = out
      @err = err
    end

    def run
      Dir.chdir(@repo) do
        head_rev = @head || ENV["ORACLE_GUARD_HEAD"] || "HEAD"
        return report_missing_rev("head", [head_rev]) unless git_ok?("rev-parse", "--verify", head_rev)

        base_rev = resolve_base(@base)
        return 2 unless base_rev

        merge_base = git!("merge-base", base_rev, head_rev).strip
        merge_sha = git!("rev-parse", head_rev).strip
        @out.puts "oracle-guard merge commit: #{merge_sha}"
        pr_head = event_head_sha
        @out.puts "oracle-guard pull request head: #{pr_head}" if pr_head
        findings = compare(merge_base, head_rev)
        labels = @labels.nil? ? event_labels : @labels
        report(findings, labels)
      end
    rescue GitError => error
      @err.puts "oracle-guard: #{error.message}"
      2
    end

    def compare(base_rev, head_rev)
      findings = []
      findings.concat(guard_file_findings(base_rev, head_rev))
      findings.concat(contract_findings(base_rev, head_rev))
      findings.concat(disable_findings(base_rev, head_rev))
      findings.concat(early_exit_findings(base_rev, head_rev))
      findings.concat(expect_findings(base_rev, head_rev))
      findings.concat(mutate_flag_findings(base_rev, head_rev))
      findings.concat(guard_invocation_findings(base_rev, head_rev))
      findings.concat(result_findings(base_rev, head_rev))
      findings.concat(property_findings(base_rev, head_rev))
      findings.concat(document_findings(base_rev, head_rev))
      findings
    end

    private

    def resolve_base(explicit)
      candidates = base_candidates(explicit)
      resolved = candidates.find { |ref| git_ok?("rev-parse", "--verify", ref) }
      return resolved if resolved

      @err.puts "oracle-guard: cannot resolve a base revision from #{candidates.join(', ')}"
      nil
    end

    def base_candidates(explicit)
      return [explicit] if explicit && !explicit.empty?

      [
        ENV["ORACLE_GUARD_BASE"],
        (ENV["GITHUB_BASE_REF"] && "origin/#{ENV["GITHUB_BASE_REF"]}"),
        ENV["GITHUB_BASE_REF"],
        "origin/main",
        "main",
        "origin/master",
        "master"
      ].compact.reject(&:empty?).uniq
    end

    def report_missing_rev(kind, candidates)
      @err.puts "oracle-guard: cannot resolve a #{kind} revision from #{candidates.join(', ')}"
      2
    end

    def guard_file_findings(base_rev, head_rev)
      GUARD_FILES.filter_map do |path|
        next unless file_exists?(base_rev, path)
        next if file_exists?(head_rev, path) && file_at(base_rev, path) == file_at(head_rev, path)

        Finding.new(kind: "guard", detail: "changed guard file #{path}")
      end
    end

    def contract_findings(base_rev, head_rev)
      before = declarations_at(base_rev)
      after = declarations_at(head_rev)
      findings = []
      findings.concat(named_contract_findings(before[:named], after[:named]))
      findings.concat(named_invariant_findings(before[:invariants], after[:invariants]))
      findings.concat(anonymous_record_findings(before[:anonymous], after[:anonymous]))
      findings
    end

    def named_contract_findings(before_named, after_named)
      findings = []
      before_named.each do |key, clauses|
        current = after_named[key]
        findings << Finding.new(kind: "contract", detail: "removed or moved contract #{format_key(key)}") unless current
        next unless current

        append_clause_findings(findings, key, clauses, current)
        append_added_guard_finding(findings, key, clauses, current)
      end
      findings
    end

    def append_clause_findings(findings, key, before_clauses, after_clauses)
      missing_clause_records(before_clauses, after_clauses).each do |clause|
        findings << Finding.new(
          kind: "contract",
          detail: "removed or weakened #{clause[:display]} on #{format_key(key)} at #{clause[:location]}"
        )
      end
    end

    def append_added_guard_finding(findings, key, before_clauses, after_clauses)
      before_guards = before_clauses.count { |clause| clause[:name] == :guard }
      after_guards = after_clauses.count { |clause| clause[:name] == :guard }
      return unless before_guards.zero? && after_guards.positive?

      findings << Finding.new(
        kind: "contract",
        detail: "added guard clause to existing contract #{format_key(key)}"
      )
    end

    def named_invariant_findings(before_invariants, after_invariants)
      findings = []
      before_invariants.each do |key, blocks|
        remaining = Array(after_invariants[key]).dup
        blocks.each do |before_clauses|
          match_index = remaining.index { |after_clauses| invariant_preserved?(before_clauses, after_clauses) }
          remaining.delete_at(match_index) if match_index
          next if match_index

          location = before_clauses.first&.dig(:location) || key.join(" ")
          findings << Finding.new(
            kind: "invariant",
            detail: "removed or weakened invariant on #{key[0]} #{key[1]} at #{location}"
          )
        end
      end
      findings
    end

    def invariant_preserved?(before_clauses, after_clauses)
      return false unless missing_clause_records(before_clauses, after_clauses).empty?

      before_guards = before_clauses.count { |clause| clause[:name] == :guard }
      after_guards = after_clauses.count { |clause| clause[:name] == :guard }
      !(before_guards.zero? && after_guards.positive?)
    end

    def declarations_at(rev)
      records = { named: {}, invariants: Hash.new { |h, k| h[k] = [] }, anonymous: [] }
      guarded_files(rev).each do |path|
        next unless contract_path?(path)

        collect_file_declarations(rev, path, records)
      end
      records
    end

    def collect_file_declarations(rev, path, records)
      source = file_at(rev, path)
      parsed = Prism.parse(source)
      return record_parse_error(records, path) unless parsed.success?

      area = path.split("/").first
      collect_node_declarations(parsed.value, path, area, [], false, records, source)
    end

    def record_parse_error(records, path)
      records[:named][["parse", path, "", false]] = [
        { name: :parse, ast: "parse error", display: "parse error", location: path }
      ]
    end

    def contract_path?(path)
      return false unless path.end_with?(".rb")
      return false if EXCLUDED_TEST_PATHS.any? { |pattern| path.match?(pattern) }

      CONTRACT_ROOTS.include?(path.split("/").first)
    end

    def collect_node_declarations(node, path, area, owner, singleton, records, source)
      return unless node.is_a?(Prism::Node)
      return if conditional_node?(node)

      case node
      when Prism::ProgramNode
        collect_statement_list(node.statements&.body, path, area, owner, singleton, records, source)
      when Prism::StatementsNode
        collect_statement_list(node.body, path, area, owner, singleton, records, source)
      when Prism::ClassNode, Prism::ModuleNode
        next_owner = owner + [constant_path_name(node.constant_path)]
        collect_statement_list(node.body&.body, path, area, next_owner, false, records, source)
      when Prism::SingletonClassNode
        collect_statement_list(node.body&.body, path, area, owner, true, records, source)
      when Prism::CallNode
        collect_call_declarations(node, path, area, owner, singleton, records, source)
      else
        node.compact_child_nodes.each do |child|
          collect_node_declarations(child, path, area, owner, singleton, records, source)
        end
      end
    end

    def collect_call_declarations(node, path, area, owner, singleton, records, source)
      return collect_anonymous_block(node, path, area, owner, singleton, records, source) if anonymous_class_block?(node)

      node.compact_child_nodes.each do |child|
        collect_node_declarations(child, path, area, owner, singleton, records, source)
      end
    end

    def collect_anonymous_block(node, path, area, owner, singleton, records, source)
      body = node.block&.body
      statements = body.is_a?(Prism::StatementsNode) ? body.body : Array(body)
      collect_statement_list(statements, path, area, owner + ["anonymous"], singleton, records, source)
    end

    def collect_statement_list(statements, path, area, owner, singleton, records, source)
      pending = nil
      Array(statements).each do |statement|
        pending = process_statement(statement, pending, path, area, owner, singleton, records, source)
      end
      store_contract(records, area, path, owner, "", singleton, pending) if pending
    end

    def process_statement(statement, pending, path, area, owner, singleton, records, source)
      return extract_clauses(statement, CONTRACT_CLAUSES, source, path) if contract_call?(statement)
      return store_invariant_and_keep(statement, pending, records, area, path, owner, source) if invariant_call?(statement)
      return pending if pending && declaration_window_node?(statement)

      attached = pending ? extract_attached_def(statement) : nil
      attach_pending_method(attached, pending, records, area, path, owner, singleton) if attached
      collect_node_declarations(statement, path, area, owner, singleton, records, source)
      nil
    end

    def extract_attached_def(statement)
      return statement if statement.is_a?(Prism::DefNode)
      return nil unless statement.is_a?(Prism::CallNode) && statement.receiver.nil? && VISIBILITY_MODIFIERS.include?(statement.name)

      args = statement.arguments&.arguments || []
      args.length == 1 && args.first.is_a?(Prism::DefNode) ? args.first : nil
    end

    def store_invariant_and_keep(statement, pending, records, area, path, owner, source)
      clauses = extract_clauses(statement, INVARIANT_CLAUSES, source, path)
      store_invariant(records, area, path, owner, clauses)
      pending
    end

    def attach_pending_method(def_node, pending, records, area, path, owner, singleton)
      is_singleton = singleton || !def_node.receiver.nil?
      store_contract(records, area, path, owner, def_node.name.to_s, is_singleton, pending)
    end

    def store_contract(records, area, path, owner, method_name, singleton, clauses)
      owner_name = owner.join("::")
      return store_anonymous(records, path, "contract", method_name, singleton, clauses) if owner.last == "anonymous" || owner_name.empty?

      records[:named][[area, owner_name, method_name, singleton]] = clauses
    end

    def store_invariant(records, area, path, owner, clauses)
      owner_name = owner.join("::")
      return store_anonymous(records, path, "invariant", "", false, clauses) if owner.last == "anonymous" || owner_name.empty?

      records[:invariants][[area, owner_name]] << clauses
    end

    def store_anonymous(records, path, kind, method_name, singleton, clauses)
      records[:anonymous] << {
        kind: kind,
        path: path,
        method: method_name,
        singleton: singleton,
        clauses: clauses,
        fingerprint: clauses.map { |clause| clause[:ast] }.sort.join("\n")
      }
    end

    def anonymous_record_findings(before, after)
      before_groups = anonymous_groups(before)
      after_groups = anonymous_groups(after)
      reconcile_renamed_anonymous(before_groups, after_groups)
      collect_missing_anonymous(before, before_groups, after_groups)
    end

    def reconcile_renamed_anonymous(before_groups, after_groups)
      unmatched_before = before_groups.keys - after_groups.keys
      unmatched_after = after_groups.keys - before_groups.keys
      unmatched_before.each do |path|
        renamed = unmatched_after.find do |candidate|
          after_groups[candidate] == before_groups[path] && rename_keeps_discovery?(path, candidate)
        end
        next unless renamed

        unmatched_after.delete(renamed)
        before_groups.delete(path)
        after_groups.delete(renamed)
      end
    end

    def collect_missing_anonymous(before, before_groups, after_groups)
      findings = []
      before_groups.each do |path, counts|
        current = after_groups[path] || Hash.new(0)
        missing_counts(counts, current).each do |key, count|
          sample = before.find { |record| record[:path] == path && anonymous_key(record) == key }
          location = sample&.dig(:clauses)&.first&.dig(:location) || path
          kind = sample&.dig(:kind) || "contract"
          findings << Finding.new(
            kind: kind,
            detail: "removed or moved anonymous #{kind} in #{path} at #{location} (#{count})"
          )
        end
      end
      findings
    end

    def anonymous_groups(records)
      records.each_with_object(Hash.new { |hash, path| hash[path] = Hash.new(0) }) do |record, groups|
        groups[record[:path]][anonymous_key(record)] += 1
      end
    end

    def anonymous_key(record)
      "#{record[:kind]}:#{record[:method]}:#{record[:singleton]}:#{record[:fingerprint]}"
    end

    def rename_keeps_discovery?(before_path, after_path)
      return false unless before_path.split("/").first == after_path.split("/").first

      discovered_test?(before_path) == discovered_test?(after_path)
    end

    def discovered_test?(path)
      path.match?(%r{\A(?:test/.+_test|spec/.+_spec)\.rb\z})
    end

    def missing_clause_records(before, after)
      remaining = after.map { |clause| clause[:ast] }
      before.select do |clause|
        index = remaining.index(clause[:ast])
        remaining.delete_at(index) if index
        !index
      end
    end

    def contract_call?(node)
      node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :contract && node.block.is_a?(Prism::BlockNode)
    end

    def invariant_call?(node)
      node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :invariant && node.block.is_a?(Prism::BlockNode)
    end

    def declaration_window_node?(node)
      return false unless node.is_a?(Prism::CallNode) && node.receiver.nil?
      return true if VISIBILITY_MODIFIERS.include?(node.name) && node.arguments.nil? && node.block.nil?

      node.name == :sig && node.arguments.nil? && node.block.is_a?(Prism::BlockNode)
    end

    def extract_clauses(block_call, allowed_names, source, path)
      body = block_call.block.body
      statements = body.is_a?(Prism::StatementsNode) ? body.body : Array(body)
      statements.filter_map do |statement|
        next if conditional_node?(statement)
        next unless statement.is_a?(Prism::CallNode) && statement.receiver.nil?
        next unless allowed_names.include?(statement.name)

        line = statement.location.start_line
        {
          name: statement.name,
          ast: normalize_ast(statement).inspect,
          display: "#{statement.name} #{clause_source(source, line)}",
          location: "#{path}:#{line}"
        }
      end
    end

    def clause_source(source, line)
      text = source.lines[line - 1].to_s.strip
      text.end_with?("do", "{") ? "#{text} ..." : text
    end

    def conditional_node?(node)
      node.is_a?(Prism::IfNode) ||
        node.is_a?(Prism::UnlessNode) ||
        node.is_a?(Prism::WhileNode) ||
        node.is_a?(Prism::UntilNode) ||
        node.is_a?(Prism::CaseNode) ||
        node.is_a?(Prism::CaseMatchNode)
    end

    def anonymous_class_block?(node)
      return false unless node.is_a?(Prism::CallNode) && node.block.is_a?(Prism::BlockNode)
      return true if EVAL_BLOCK_NAMES.include?(node.name)

      node.name == :new && constructor_receiver?(node.receiver)
    end

    def constructor_receiver?(receiver)
      return false unless receiver.is_a?(Prism::ConstantReadNode) || receiver.is_a?(Prism::ConstantPathNode)

      CONSTRUCTOR_NAMES.include?(receiver.name.to_s)
    end

    def constant_path_name(node)
      return node.name.to_s if node.is_a?(Prism::ConstantReadNode)
      return constant_path_chain(node) if node.is_a?(Prism::ConstantPathNode)

      node.location.slice
    end

    def constant_path_chain(node)
      return node.name.to_s unless node.parent

      "#{constant_path_name(node.parent)}::#{node.name}"
    end

    def disable_findings(base_rev, head_rev)
      before = disable_calls(base_rev)
      after = disable_calls(head_rev)
      after.filter_map do |path, count|
        added = count - before[path].to_i
        next unless added.positive?

        Finding.new(kind: "disable", detail: "added #{added} Trustmark.disable! call(s) in #{path}")
      end
    end

    def disable_calls(rev)
      counts = Hash.new(0)
      guarded_files(rev).each do |path|
        next unless contract_path?(path)

        parsed = Prism.parse(file_at(rev, path))
        next unless parsed.success?

        counts[path] += count_disable_calls(parsed.value)
      end
      counts
    end

    def count_disable_calls(node)
      return 0 unless node.is_a?(Prism::Node)

      here = disable_call_node?(node) ? 1 : 0
      here + node.compact_child_nodes.sum { |child| count_disable_calls(child) }
    end

    def disable_call_node?(node)
      return false unless node.is_a?(Prism::CallNode) && node.name == :disable!

      trustmark_const_receiver?(node.receiver)
    end

    def trustmark_const_receiver?(receiver)
      return true if receiver.is_a?(Prism::ConstantReadNode) && receiver.name == :Trustmark

      receiver.is_a?(Prism::ConstantPathNode) && receiver.parent.nil? && receiver.name == :Trustmark
    end

    def early_exit_findings(base_rev, head_rev)
      findings = []
      renames = renamed_paths(base_rev, head_rev)
      protected_ruby_files(head_rev).each do |path|
        base_path = renames[path] || path
        append_early_exit_file_findings(findings, base_rev, head_rev, base_path, path)
      end
      findings
    end

    def append_early_exit_file_findings(findings, base_rev, head_rev, base_path, path)
      before_source = file_exists?(base_rev, base_path) ? file_at(base_rev, base_path) : nil
      after_source = file_at(head_rev, path)
      before_keys = before_source ? early_exit_keys(before_source) : Hash.new(0)
      after_keys = early_exit_keys(after_source)
      missing_counts(after_keys, before_keys).each do |key, count|
        findings << Finding.new(kind: "exit", detail: "added or moved file-level early exit in #{path}: #{key} (#{count})")
      end
      append_end_marker_finding(findings, before_source, after_source, path)
    end

    def append_end_marker_finding(findings, before_source, after_source, path)
      before_line = before_source ? end_marker_line(before_source) : nil
      after_line = end_marker_line(after_source)
      return unless after_line
      return if before_line && after_line >= before_line

      findings << Finding.new(kind: "exit", detail: "added __END__ in #{path}")
    end

    def protected_ruby_files(rev)
      guarded_files(rev).select do |path|
        path == "Rakefile" || contract_path?(path)
      end
    end

    def early_exit_keys(source)
      counts = Hash.new(0)
      early_exits(source).each { |entry| counts[entry] += 1 }
      counts
    end

    def early_exits(source)
      parsed = Prism.parse(source)
      return [] unless parsed.success?

      oracle_offsets = []
      collect_prism_oracles(parsed.value, oracle_offsets)
      Array(parsed.value.statements&.body).flat_map do |statement|
        exits = []
        collect_prism_exits(statement, false, exits)
        exits.map do |node|
          offset = node.location.start_offset
          before = oracle_offsets.count { |oracle_offset| oracle_offset < offset }
          "#{statement.location.slice.strip} before #{before} oracle(s)"
        end
      end
    end

    def collect_prism_oracles(node, oracle_offsets)
      return unless node.is_a?(Prism::Node)

      oracle_offsets << node.location.start_offset if oracle_node?(node)
      node.compact_child_nodes.each { |child| collect_prism_oracles(child, oracle_offsets) }
    end

    def collect_prism_exits(node, inside_scope, exits)
      return unless node.is_a?(Prism::Node)

      nested = inside_scope || node.is_a?(Prism::DefNode) || node.is_a?(Prism::BlockNode) || node.is_a?(Prism::LambdaNode)
      exits << node if !nested && early_exit_node?(node)
      node.compact_child_nodes.each { |child| collect_prism_exits(child, nested, exits) }
    end

    def oracle_node?(node)
      return true if node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode) || node.is_a?(Prism::DefNode)

      node.is_a?(Prism::CallNode) && [:contract, :invariant].include?(node.name)
    end

    def early_exit_node?(node)
      return true if node.is_a?(Prism::ReturnNode)
      return false unless node.is_a?(Prism::CallNode)

      %i[exit exit! abort].include?(node.name)
    end

    def end_marker_line(source)
      source.lines.index { |line| line.match?(/\A__END__\r?\n?\z/) }&.+(1)
    end

    def expect_findings(base_rev, head_rev)
      before = expect_entries(base_rev)
      after = expect_entries(head_rev)
      missing_counts(before, after).map do |name, count|
        Finding.new(kind: "expect", detail: "removed --expect entry (#{count}): #{name}")
      end
    end

    def expect_entries(rev)
      counts = Hash.new(0)
      guarded_files(rev).each do |path|
        next unless oracle_source?(path)

        scan_expect_lines(strip_comments(path, file_at(rev, path)), counts)
      end
      counts
    end

    def scan_expect_lines(source, counts)
      source.each_line do |line|
        line.scan(/--expect(?:\s*=\s*|\s+|["']\s*,\s*["'])["']?([A-Za-z0-9_:]+[#.][A-Za-z0-9_]+[?!]?)["']?/) do |match|
          counts[match.first] += 1
        end
      end
    end

    def mutate_flag_findings(base_rev, head_rev)
      before = workflow_pattern_count(base_rev, /--mutate\b/)
      after = workflow_pattern_count(head_rev, /--mutate\b/)
      return [] if after >= before

      [Finding.new(kind: "mutate", detail: "removed --mutate verification flag (#{before - after})")]
    end

    def guard_invocation_findings(base_rev, head_rev)
      before = workflow_pattern_count(base_rev, /\btrustmark\s+guard\b/)
      after = workflow_pattern_count(head_rev, /\btrustmark\s+guard\b/)
      return [] if after >= before

      [Finding.new(kind: "guard", detail: "removed trustmark guard invocation (#{before - after})")]
    end

    def workflow_pattern_count(rev, pattern)
      guarded_files(rev).sum do |path|
        next 0 unless workflow_or_rake_path?(path)

        strip_comments(path, file_at(rev, path)).each_line.count { |line| line.match?(pattern) }
      end
    end

    def strip_comments(path, source)
      return strip_ruby_comments(source) if ruby_source_path?(path)

      source.each_line.map { |line| line.sub(/(?:\A|\s)#.*\z/, "\n") }.join
    end

    def ruby_source_path?(path)
      path == "Rakefile" || path.end_with?(".rb") || path.start_with?("exe/")
    end

    def strip_ruby_comments(source)
      parsed = Prism.parse(source)
      return source.each_line.map { |line| line.sub(/(?:\A|\s)#.*\z/, "\n") }.join unless parsed.success?

      bytes = source.dup.b
      parsed.comments.each do |comment|
        loc = comment.location
        bytes[loc.start_offset, loc.length] = " " * loc.length
      end
      bytes.force_encoding(source.encoding)
    end

    def workflow_or_rake_path?(path)
      path == "Rakefile" || path.start_with?(".github/", "script/")
    end

    def result_findings(base_rev, head_rev)
      before = proved_expectations(base_rev)
      after = proved_expectations(head_rev)
      missing_counts(before, after).map do |text, count|
        Finding.new(kind: "result", detail: "removed or weakened proved expectation (#{count}): #{text}")
      end
    end

    def proved_expectations(rev)
      counts = Hash.new(0)
      guarded_files(rev).each do |path|
        next unless path.end_with?("self_verification_test.rb", "self_verification_spec.rb")

        file_at(rev, path).each_line do |line|
          next unless line.match?(/:proved\b|\bPROVED\b/)

          counts[normalize_text(line)] += 1
        end
      end
      counts
    end

    def property_findings(base_rev, head_rev)
      before = property_methods(base_rev)
      after = property_methods(head_rev)
      findings = []
      before.each { |key, info| append_property_finding(findings, key, info, after[key]) }
      findings
    end

    def append_property_finding(findings, key, info, current)
      return findings << Finding.new(kind: "property", detail: "removed, renamed, or skipped property test #{key.join(' ')} at #{info[:path]}:#{info[:line]}") unless current
      return findings << Finding.new(kind: "property", detail: "skipped property test #{key.join(' ')}") if current[:skipped]

      findings << Finding.new(kind: "property", detail: "changed property test body #{key.join(' ')}") if current[:body] != info[:body]
      info[:samples].each do |sample, count|
        next if current[:samples][sample].to_i >= count

        findings << Finding.new(kind: "property", detail: "reduced sample count in property test #{key.join(' ')}: #{sample}")
      end
    end

    def property_methods(rev)
      methods = {}
      guarded_files(rev).each do |path|
        next unless test_path?(path)

        parsed = Prism.parse(file_at(rev, path))
        next unless parsed.success?

        collect_property_methods(parsed.value, path, [], methods)
      end
      methods
    end

    def test_path?(path)
      return false unless path.end_with?(".rb")
      return false if EXCLUDED_TEST_PATHS.any? { |pattern| path.match?(pattern) }

      path.start_with?("test/", "spec/")
    end

    def collect_property_methods(node, path, owner, methods)
      return unless node.is_a?(Prism::Node)
      return if conditional_node?(node)

      case node
      when Prism::ClassNode, Prism::ModuleNode
        next_owner = owner + [constant_path_name(node.constant_path)]
        collect_property_methods(node.body, path, next_owner, methods)
      when Prism::DefNode
        record_property_method(node, path, owner, methods)
      else
        node.compact_child_nodes.each { |child| collect_property_methods(child, path, owner, methods) }
      end
    end

    def record_property_method(def_node, path, owner, methods)
      method_name = def_node.name.to_s
      return unless property_test?(path, method_name)

      body_ast = normalize_ast(def_node.body).inspect
      methods[[path, owner.join("::"), method_name]] = {
        path: path,
        line: def_node.location.start_line,
        body: body_ast,
        samples: collect_sample_counts(def_node.body),
        skipped: contains_skip_call?(def_node.body)
      }
    end

    def property_test?(path, method_name)
      path.match?(/property/i) || method_name.match?(/property|exhaustive/)
    end

    def collect_sample_counts(node, counts = Hash.new(0))
      return counts unless node.is_a?(Prism::Node)

      counts[node.value.to_s] += 1 if node.is_a?(Prism::IntegerNode)
      record_times_sample(node, counts) if node.is_a?(Prism::CallNode) && node.name == :times
      node.compact_child_nodes.each { |child| collect_sample_counts(child, counts) }
      counts
    end

    def record_times_sample(node, counts)
      return unless node.receiver.is_a?(Prism::IntegerNode)

      counts["#{node.receiver.value}.times"] += 1
    end

    def contains_skip_call?(node)
      return false unless node.is_a?(Prism::Node)
      return true if node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :skip

      node.compact_child_nodes.any? { |child| contains_skip_call?(child) }
    end

    def document_findings(base_rev, head_rev)
      guarded_documents(base_rev).flat_map do |path|
        before = document_lines(base_rev, path)
        next [Finding.new(kind: "document", detail: "deleted guarded document #{path}")] unless file_exists?(head_rev, path)

        missing_counts(before, document_lines(head_rev, path)).map do |line, count|
          Finding.new(kind: "document", detail: "removed line from #{path} (#{count}): #{line}")
        end
      end
    end

    def guarded_documents(rev)
      files = guarded_files(rev)
      adrs = files.select { |path| ADR_PATTERNS.any? { |pattern| path.match?(pattern) } }
      docs = VERIFICATION_DOCS.select { |path| files.include?(path) }
      (adrs + docs).uniq
    end

    def document_lines(rev, path)
      counts = Hash.new(0)
      file_at(rev, path).each_line do |line|
        text = normalize_text(line)
        counts[text] += 1 unless text.empty?
      end
      counts
    end

    def normalize_ast(node)
      return nil if node.nil?
      return node.map { |item| normalize_ast(item) } if node.is_a?(Array)
      return node unless node.is_a?(Prism::Node)

      normalize_prism_node(node)
    end

    def normalize_prism_node(node)
      case node
      when Prism::StringNode
        [:str, node.unescaped]
      when Prism::SymbolNode
        [:sym, node.unescaped]
      when Prism::IntegerNode
        [:int, node.value]
      when Prism::FloatNode
        [:float, node.value]
      else
        normalize_generic_node(node)
      end
    end

    def normalize_generic_node(node)
      fields = node.deconstruct_keys(nil).each_with_object([]) do |(key, value), acc|
        next if ignored_ast_key?(key)

        acc << [key, normalize_ast(value)]
      end
      [node.class.name, fields]
    end

    def ignored_ast_key?(key)
      IGNORED_AST_KEYS.include?(key) || key.to_s.end_with?("_loc", "_keyword")
    end

    def missing_counts(before, after)
      before.each_with_object({}) do |(key, count), missing|
        remaining = count - after[key].to_i
        missing[key] = remaining if remaining.positive?
      end
    end

    def report(findings, labels)
      return report_clean if findings.empty?

      @out.puts "oracle-guard: flagged items:"
      findings.each { |finding| @out.puts "- #{finding.detail}" }
      return report_overridden if labels.include?(@override_label)

      @out.puts "oracle-guard failed. A maintainer can apply the label #{@override_label} after an explicit decision on this change."
      1
    end

    def report_clean
      @out.puts "oracle-guard: no removed or weakened contracts, invariants, proofs, property tests, or verification limits."
      0
    end

    def report_overridden
      @out.puts "oracle-guard: override label #{@override_label} is present; the flagged items are allowed."
      0
    end

    def event_head_sha
      event = github_event
      event&.dig("pull_request", "head", "sha")
    end

    def event_labels
      event = github_event
      return [] unless event

      Array(event.dig("pull_request", "labels")).map { |label| label["name"] }
    end

    def github_event
      path = ENV["GITHUB_EVENT_PATH"]
      return nil if path.nil? || path.empty? || !File.file?(path)

      JSON.parse(File.read(path))
    rescue JSON::ParserError
      nil
    end

    def format_key(key)
      area, owner, method_name, singleton = key
      "#{area} #{owner}#{singleton ? '.' : '#'}#{method_name}"
    end

    def normalize_text(text)
      text.gsub(/\s+/, " ").strip
    end

    def oracle_source?(path)
      return false if EXCLUDED_TEST_PATHS.any? { |pattern| path.match?(pattern) }

      path == "Rakefile" || path.start_with?(".github/", "script/", "test/", "spec/", "exe/", "lib/")
    end

    def renamed_paths(base_rev, head_rev)
      git!("diff", "--name-status", "-M", base_rev, head_rev).each_line.with_object({}) do |line, renames|
        status, old_path, new_path = line.split("\t").map(&:strip)
        renames[new_path] = old_path if status&.start_with?("R") && new_path
      end
    end

    def guarded_files(rev)
      git!("ls-tree", "-r", "--name-only", rev).split("\n")
    end

    def file_at(rev, path)
      git!("show", "#{rev}:#{path}")
    end

    def file_exists?(rev, path)
      git_ok?("cat-file", "-e", "#{rev}:#{path}")
    end

    def git!(*args)
      output, status = Open3.capture2e("git", *args)
      raise GitError, "git #{args.join(' ')} failed: #{output.strip}" unless status.success?

      output
    end

    def git_ok?(*args)
      _output, status = Open3.capture2e("git", *args)
      status.success?
    end
  end
end
