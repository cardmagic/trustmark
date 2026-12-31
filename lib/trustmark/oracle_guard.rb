# frozen_string_literal: true

require "json"
require "open3"
require "prism"
require "yaml"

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
    EVAL_BLOCK_NAMES = %i[class_eval module_eval instance_eval].freeze
    CLASS_CONSTRUCTORS = %w[Class Module Struct].freeze
    RSPEC_EXAMPLE_NAMES = %i[it specify example].freeze
    RSPEC_SKIPPED_NAMES = %i[xit xspecify xexample].freeze
    RSPEC_GROUP_NAMES = %i[describe context].freeze
    RSPEC_SKIPPED_GROUP_NAMES = %i[xdescribe xcontext].freeze
    SHELL_EXEC_NAMES = %i[sh system exec].freeze
    YAML_NON_COMMAND_KEYS = %w[name id description].freeze
    RUBY_EOF_BYTES = [0x00, 0x04, 0x1A].freeze
    IGNORED_AST_KEYS = %i[node_id location opening closing if_keyword then_keyword end_keyword].freeze
    EXPECT_PATTERN = /--expect(?:\s*=\s*|\s+|["']\s*,\s*["'])["']?(?:\x01\d+\x02)*([A-Za-z0-9_:]+[#.](?:[A-Za-z0-9_]+[?!=]?|<=>|===|==|!=|=~|!~|<=|>=|<<|>>|\*\*|\[\]=?|[-+!~]@|[+\-*\/%<>&|^~]))["']?/
    GUARD_INVOCATION_PATTERN = /\btrustmark(?:["']\s*,\s*["']|\s+)guard\b/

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
      @placeholder_seq = 0
    end

    def run
      return report_missing_repo unless Dir.exist?(@repo)

      toplevel = resolve_toplevel(@repo)
      Dir.chdir(toplevel) { run_in_repo }
    rescue GitError => error
      @err.puts "oracle-guard: #{error.message}"
      2
    end

    def compare(base_rev, head_rev)
      renames = renamed_paths(base_rev, head_rev)
      findings = []
      findings.concat(guard_file_findings(base_rev, head_rev))
      findings.concat(contract_findings(base_rev, head_rev, renames))
      findings.concat(disable_findings(base_rev, head_rev, renames))
      findings.concat(early_exit_findings(base_rev, head_rev, renames))
      findings.concat(expect_findings(base_rev, head_rev))
      findings.concat(mutate_flag_findings(base_rev, head_rev))
      findings.concat(guard_invocation_findings(base_rev, head_rev))
      findings.concat(result_findings(base_rev, head_rev))
      findings.concat(property_findings(base_rev, head_rev))
      findings.concat(document_findings(base_rev, head_rev))
      findings
    end

    private

    def run_in_repo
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

    def resolve_toplevel(dir)
      Dir.chdir(dir) { git!("rev-parse", "--show-toplevel").strip }
    end

    def report_missing_repo
      @err.puts "oracle-guard: repository directory not found: #{@repo}"
      2
    end

    def resolve_base(explicit)
      candidates = base_candidates(explicit)
      resolved = candidates.find { |ref| git_ok?("rev-parse", "--verify", ref) }
      return resolved if resolved

      @err.puts "oracle-guard: cannot resolve a base revision from #{candidates.join(', ')}"
      nil
    end

    def base_candidates(explicit)
      return [explicit] if present?(explicit)
      return [ENV["ORACLE_GUARD_BASE"]] if present?(ENV["ORACLE_GUARD_BASE"])
      return ["origin/#{ENV["GITHUB_BASE_REF"]}", ENV["GITHUB_BASE_REF"]].uniq if present?(ENV["GITHUB_BASE_REF"])

      %w[origin/main main origin/master master]
    end

    def present?(value)
      !value.nil? && !value.empty?
    end

    def report_missing_rev(kind, candidates)
      @err.puts "oracle-guard: cannot resolve a #{kind} revision from #{candidates.join(', ')}"
      2
    end

    def guard_file_findings(base_rev, head_rev)
      GUARD_FILES.filter_map do |path|
        raw = path.b
        next unless file_exists?(base_rev, raw)
        next if file_exists?(head_rev, raw) && file_bytes_at(base_rev, raw) == file_bytes_at(head_rev, raw)

        Finding.new(kind: "guard", detail: "changed guard file #{path}")
      end
    end

    def contract_findings(base_rev, head_rev, renames)
      before = declarations_at(base_rev)
      after = declarations_at(head_rev)
      reverse_renames = renames.invert
      findings = []
      findings.concat(parse_error_findings(before[:parse_errors], after[:parse_errors]))
      findings.concat(named_contract_findings(before[:named], after[:named], reverse_renames))
      findings.concat(named_invariant_findings(before[:invariants], after[:invariants], reverse_renames))
      findings.concat(anonymous_record_findings(before[:anonymous], after[:anonymous]))
      findings
    end

    def parse_error_findings(before_errors, after_errors)
      after_errors.filter_map do |path|
        next if before_errors.include?(path)

        Finding.new(kind: "parse", detail: "introduced Ruby syntax error in #{display_path(path)}")
      end
    end

    def named_contract_findings(before_named, after_named, reverse_renames)
      findings = []
      before_named.each do |key, before_list|
        after_all = Array(after_named[key])
        after_pool = after_all.dup
        append_named_contract_key_findings(findings, key, before_list, after_pool, reverse_renames)
        append_weaker_duplicate_findings(findings, key, before_list, after_all)
      end
      findings
    end

    def append_named_contract_key_findings(findings, key, before_list, after_pool, reverse_renames)
      moved_candidates = match_same_path_contracts(findings, key, before_list, after_pool, reverse_renames)
      match_moved_contracts(findings, key, moved_candidates, after_pool)
    end

    def match_same_path_contracts(findings, key, before_list, after_pool, reverse_renames)
      moved_candidates = []
      before_list.group_by { |rec| rec[:path] }.each do |path, path_before|
        effective_path = reverse_renames[path] || path
        path_after = after_pool.select { |rec| rec[:path] == effective_path }
        next moved_candidates.concat(path_before) if path_after.empty?

        verify_path_contracts(findings, key, effective_path, path_before, after_pool)
      end
      moved_candidates
    end

    def verify_path_contracts(findings, key, effective_path, path_before, after_pool)
      path_before.each do |before_rec|
        matched = consume_matching_record(after_pool, before_rec[:clauses], effective_path)
        next if matched

        candidate = consume_any_at_path(after_pool, effective_path)
        append_unmatched_contract_finding(findings, key, before_rec[:clauses], candidate)
      end
    end

    def match_moved_contracts(findings, key, before_list, after_pool)
      before_list.each do |before_rec|
        matched = consume_matching_record(after_pool, before_rec[:clauses], nil)
        next if matched

        candidate = after_pool.shift
        append_unmatched_contract_finding(findings, key, before_rec[:clauses], candidate)
      end
    end

    def append_weaker_duplicate_findings(findings, key, before_list, after_all)
      after_all.each do |after_rec|
        preserved = before_list.any? { |before_rec| clauses_preserved?(before_rec[:clauses], after_rec[:clauses]) }
        next if preserved

        location = after_rec[:clauses].first&.dig(:location) || display_path(after_rec[:path])
        findings << Finding.new(
          kind: "contract",
          detail: "weaker duplicate contract on #{format_key(key)} at #{location}"
        )
      end
    end

    def consume_matching_record(after_pool, before_clauses, required_path)
      index = after_pool.index do |rec|
        (required_path.nil? || rec[:path] == required_path) && clauses_preserved?(before_clauses, rec[:clauses])
      end
      return nil unless index

      after_pool.delete_at(index)
    end

    def consume_any_at_path(after_pool, path)
      index = after_pool.index { |rec| rec[:path] == path }
      return nil unless index

      after_pool.delete_at(index)
    end

    def append_unmatched_contract_finding(findings, key, before_clauses, candidate)
      return findings << Finding.new(kind: "contract", detail: "removed or moved contract #{format_key(key)}") unless candidate

      append_clause_findings(findings, key, before_clauses, candidate[:clauses])
      append_added_guard_finding(findings, key, before_clauses, candidate[:clauses])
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
      return unless added_guard?(before_clauses, after_clauses)

      findings << Finding.new(
        kind: "contract",
        detail: "added guard clause to existing contract #{format_key(key)}"
      )
    end

    def named_invariant_findings(before_invariants, after_invariants, reverse_renames)
      findings = []
      before_invariants.each do |key, before_list|
        after_all = Array(after_invariants[key])
        after_pool = after_all.dup
        moved = match_same_path_invariants(findings, key, before_list, after_pool, reverse_renames)
        match_moved_invariants(findings, key, moved, after_pool)
        append_split_invariant_findings(findings, key, before_list, after_all, reverse_renames)
      end
      findings
    end

    def append_split_invariant_findings(findings, key, before_list, after_all, reverse_renames)
      return unless after_all.length > before_list.length

      before_paths = before_list.map { |rec| rec[:path] }.uniq
      after_paths = after_all.map { |rec| rec[:path] }.uniq
      return if before_paths.all? { |path| after_paths.include?(path) }
      return if before_paths.map { |path| reverse_renames[path] || path }.uniq.sort == after_paths.sort

      after_all.each do |after_rec|
        preserved = before_list.any? { |before_rec| clauses_preserved?(before_rec[:clauses], after_rec[:clauses]) }
        next if preserved

        append_invariant_finding(findings, key, after_rec)
      end
    end

    def match_same_path_invariants(findings, key, before_list, after_pool, reverse_renames)
      moved_candidates = []
      before_list.group_by { |rec| rec[:path] }.each do |path, path_before|
        effective_path = reverse_renames[path] || path
        path_after = after_pool.select { |rec| rec[:path] == effective_path }
        next moved_candidates.concat(path_before) if path_after.empty?

        path_before.each do |before_rec|
          matched = consume_matching_record(after_pool, before_rec[:clauses], effective_path)
          next if matched

          append_invariant_finding(findings, key, before_rec)
        end
      end
      moved_candidates
    end

    def match_moved_invariants(findings, key, before_list, after_pool)
      before_list.each do |before_rec|
        matched = consume_matching_record(after_pool, before_rec[:clauses], nil)
        next if matched

        append_invariant_finding(findings, key, before_rec)
      end
    end

    def append_invariant_finding(findings, key, before_rec)
      location = before_rec[:clauses].first&.dig(:location) || display_path(before_rec[:path])
      findings << Finding.new(
        kind: "invariant",
        detail: "removed or weakened invariant on #{key[0]} #{key[1]} at #{location}"
      )
    end

    def clauses_preserved?(before_clauses, after_clauses)
      missing_clause_records(before_clauses, after_clauses).empty? && !added_guard?(before_clauses, after_clauses)
    end

    def added_guard?(before_clauses, after_clauses)
      before_guards = before_clauses.count { |clause| clause[:name] == :guard }
      after_guards = after_clauses.count { |clause| clause[:name] == :guard }
      before_guards.zero? && after_guards.positive?
    end

    def declarations_at(rev)
      records = {
        named: Hash.new { |h, k| h[k] = [] },
        invariants: Hash.new { |h, k| h[k] = [] },
        anonymous: [],
        parse_errors: []
      }
      guarded_files(rev).each do |raw_path|
        next unless contract_path?(raw_path)

        collect_file_declarations(rev, raw_path, records)
      end
      records
    end

    def collect_file_declarations(rev, raw_path, records)
      bytes = file_bytes_at(rev, raw_path)
      parsed = Prism.parse(bytes)
      return records[:parse_errors] << raw_path unless parsed.success?

      shown_path = display_path(raw_path)
      area = shown_path.split("/").first
      source = decode_text(bytes)
      collect_node_declarations(parsed.value, raw_path, shown_path, area, [], false, records, source)
    end

    def contract_path?(raw_path)
      shown = display_path(raw_path)
      return false unless shown.end_with?(".rb")
      return false if EXCLUDED_TEST_PATHS.any? { |pattern| shown.match?(pattern) }

      CONTRACT_ROOTS.include?(shown.split("/").first)
    end

    def collect_node_declarations(node, raw_path, shown_path, area, owner, singleton, records, source)
      return unless node.is_a?(Prism::Node)
      return if conditional_node?(node)

      case node
      when Prism::ProgramNode
        collect_statement_list(node.statements&.body, raw_path, shown_path, area, owner, singleton, records, source)
      when Prism::StatementsNode
        collect_statement_list(node.body, raw_path, shown_path, area, owner, singleton, records, source)
      when Prism::ClassNode, Prism::ModuleNode
        next_owner = owner + [constant_path_name(node.constant_path)]
        collect_body_declarations(node.body, raw_path, shown_path, area, next_owner, false, records, source)
      when Prism::SingletonClassNode
        collect_body_declarations(node.body, raw_path, shown_path, area, owner, true, records, source)
      when Prism::ConstantWriteNode
        collect_const_assigned_declarations(node.name.to_s, node.value, raw_path, shown_path, area, owner, singleton, records, source)
      when Prism::ConstantPathWriteNode
        collect_const_assigned_declarations(constant_path_name(node.target), node.value, raw_path, shown_path, area, owner, singleton, records, source)
      when Prism::CallNode
        collect_call_declarations(node, raw_path, shown_path, area, owner, singleton, records, source)
      else
        node.compact_child_nodes.each do |child|
          collect_node_declarations(child, raw_path, shown_path, area, owner, singleton, records, source)
        end
      end
    end

    def collect_body_declarations(body_node, raw_path, shown_path, area, owner, singleton, records, source)
      return unless body_node
      return collect_begin_declarations(body_node, raw_path, shown_path, area, owner, singleton, records, source) if body_node.is_a?(Prism::BeginNode)

      collect_statement_list(body_statements(body_node), raw_path, shown_path, area, owner, singleton, records, source)
    end

    def collect_begin_declarations(begin_node, raw_path, shown_path, area, owner, singleton, records, source)
      collect_statement_list(body_statements(begin_node.statements), raw_path, shown_path, area, owner, singleton, records, source)
      collect_rescue_chain(begin_node.rescue_clause, raw_path, shown_path, area, owner, singleton, records, source)
      collect_statement_list(body_statements(begin_node.else_clause&.statements), raw_path, shown_path, area, owner, singleton, records, source)
      collect_statement_list(body_statements(begin_node.ensure_clause&.statements), raw_path, shown_path, area, owner, singleton, records, source)
    end

    def collect_rescue_chain(rescue_node, raw_path, shown_path, area, owner, singleton, records, source)
      while rescue_node
        collect_statement_list(body_statements(rescue_node.statements), raw_path, shown_path, area, owner, singleton, records, source)
        rescue_node = rescue_node.subsequent
      end
    end

    def body_statements(node)
      return [] if node.nil?
      return Array(node.body) if node.is_a?(Prism::StatementsNode)
      return Array(node.statements&.body) if node.is_a?(Prism::BeginNode)

      Array(node)
    end

    def collect_const_assigned_declarations(const_name, value_node, raw_path, shown_path, area, owner, singleton, records, source)
      return collect_named_constructor_block(value_node, raw_path, shown_path, area, owner + [const_name], records, source) if constructor_class_block?(value_node)

      collect_node_declarations(value_node, raw_path, shown_path, area, owner, singleton, records, source)
    end

    def collect_named_constructor_block(node, raw_path, shown_path, area, next_owner, records, source)
      collect_body_declarations(node.block&.body, raw_path, shown_path, area, next_owner, false, records, source)
    end

    def collect_call_declarations(node, raw_path, shown_path, area, owner, singleton, records, source)
      return collect_anonymous_block(node, raw_path, shown_path, area, owner, singleton, records, source) if anonymous_class_block?(node)

      node.compact_child_nodes.each do |child|
        collect_node_declarations(child, raw_path, shown_path, area, owner, singleton, records, source)
      end
    end

    def collect_anonymous_block(node, raw_path, shown_path, area, owner, singleton, records, source)
      collect_body_declarations(node.block&.body, raw_path, shown_path, area, owner + ["anonymous"], singleton, records, source)
    end

    def collect_statement_list(statements, raw_path, shown_path, area, owner, singleton, records, source)
      pending = nil
      Array(statements).each do |statement|
        pending = process_statement(statement, pending, raw_path, shown_path, area, owner, singleton, records, source)
      end
      store_contract(records, area, raw_path, owner, "", singleton, pending) if pending
    end

    def process_statement(statement, pending, raw_path, shown_path, area, owner, singleton, records, source)
      return start_contract(statement, pending, records, area, raw_path, shown_path, owner, singleton, source) if contract_call?(statement)
      return store_invariant_and_keep(statement, pending, records, area, raw_path, shown_path, owner, source) if invariant_call?(statement)

      attached = pending ? extract_attached_def(statement) : nil
      return finish_pending_contract(attached, statement, pending, records, area, raw_path, shown_path, owner, singleton, source) if attached

      collect_node_declarations(statement, raw_path, shown_path, area, owner, singleton, records, source)
      pending
    end

    def start_contract(statement, previous_pending, records, area, raw_path, shown_path, owner, singleton, source)
      store_contract(records, area, raw_path, owner, "", singleton, previous_pending) if previous_pending
      extract_clauses(statement, CONTRACT_CLAUSES, source, shown_path)
    end

    def finish_pending_contract(def_node, statement, pending, records, area, raw_path, shown_path, owner, singleton, source)
      attach_pending_method(def_node, pending, records, area, raw_path, owner, singleton)
      collect_node_declarations(statement, raw_path, shown_path, area, owner, singleton, records, source)
      nil
    end

    def extract_attached_def(statement)
      return statement if statement.is_a?(Prism::DefNode)
      return nil unless statement.is_a?(Prism::CallNode)

      args = statement.arguments&.arguments || []
      args.each do |arg|
        found = extract_attached_def(arg)
        return found if found
      end
      nil
    end

    def store_invariant_and_keep(statement, pending, records, area, raw_path, shown_path, owner, source)
      clauses = extract_clauses(statement, INVARIANT_CLAUSES, source, shown_path)
      store_invariant(records, area, raw_path, owner, clauses)
      pending
    end

    def attach_pending_method(def_node, pending, records, area, raw_path, owner, singleton)
      is_singleton = singleton || !def_node.receiver.nil?
      store_contract(records, area, raw_path, owner, def_node.name.to_s, is_singleton, pending)
    end

    def store_contract(records, area, raw_path, owner, method_name, singleton, clauses)
      owner_name = owner.join("::")
      return store_anonymous(records, raw_path, "contract", method_name, singleton, clauses) if owner.last == "anonymous" || owner_name.empty?

      records[:named][[area, owner_name, method_name, singleton]] << { path: raw_path, clauses: clauses }
    end

    def store_invariant(records, area, raw_path, owner, clauses)
      owner_name = owner.join("::")
      return store_anonymous(records, raw_path, "invariant", "", false, clauses) if owner.last == "anonymous" || owner_name.empty?

      records[:invariants][[area, owner_name]] << { path: raw_path, clauses: clauses }
    end

    def store_anonymous(records, raw_path, kind, method_name, singleton, clauses)
      records[:anonymous] << {
        kind: kind,
        path: raw_path,
        method: method_name,
        singleton: singleton,
        clauses: clauses
      }
    end

    def anonymous_record_findings(before, after)
      before_by_path = before.group_by { |record| record[:path] }
      after_by_path = after.group_by { |record| record[:path] }
      reconcile_renamed_anonymous(before_by_path, after_by_path)
      collect_missing_anonymous(before_by_path, after_by_path)
    end

    def reconcile_renamed_anonymous(before_by_path, after_by_path)
      unmatched_before = before_by_path.keys - after_by_path.keys
      unmatched_after = after_by_path.keys - before_by_path.keys
      unmatched_before.each do |path|
        renamed = unmatched_after.find do |candidate|
          rename_keeps_discovery?(path, candidate) && anonymous_list_preserved?(before_by_path[path], after_by_path[candidate])
        end
        next unless renamed

        unmatched_after.delete(renamed)
        before_by_path.delete(path)
        after_by_path.delete(renamed)
      end
    end

    def anonymous_list_preserved?(before_list, after_list)
      remaining = after_list.dup
      before_list.all? do |before_rec|
        idx = remaining.index { |after_rec| anonymous_record_preserved?(before_rec, after_rec) }
        remaining.delete_at(idx) if idx
        !idx.nil?
      end
    end

    def anonymous_record_preserved?(before_rec, after_rec)
      before_rec[:kind] == after_rec[:kind] &&
        before_rec[:method] == after_rec[:method] &&
        before_rec[:singleton] == after_rec[:singleton] &&
        clauses_preserved?(before_rec[:clauses], after_rec[:clauses])
    end

    def collect_missing_anonymous(before_by_path, after_by_path)
      findings = []
      before_by_path.each do |path, before_list|
        remaining = Array(after_by_path[path]).dup
        before_list.each do |before_rec|
          idx = remaining.index { |after_rec| anonymous_record_preserved?(before_rec, after_rec) }
          remaining.delete_at(idx) if idx
          next if idx

          shown = display_path(path)
          location = before_rec[:clauses].first&.dig(:location) || shown
          findings << Finding.new(
            kind: before_rec[:kind],
            detail: "removed or weakened anonymous #{before_rec[:kind]} in #{shown} at #{location}"
          )
        end
      end
      findings
    end

    def rename_keeps_discovery?(before_raw, after_raw)
      before_path = display_path(before_raw)
      after_path = display_path(after_raw)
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

    def extract_clauses(block_call, allowed_names, source, shown_path)
      body_statements(block_call.block.body).filter_map do |statement|
        next if conditional_node?(statement)
        next unless statement.is_a?(Prism::CallNode) && statement.receiver.nil?
        next unless allowed_names.include?(statement.name)

        line = statement.location.start_line
        {
          name: statement.name,
          ast: normalize_ast(statement).inspect,
          display: "#{statement.name} #{clause_source(source, line)}",
          location: "#{shown_path}:#{line}"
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

      constructor_class_block?(node)
    end

    def constructor_class_block?(node)
      return false unless node.is_a?(Prism::CallNode) && node.block.is_a?(Prism::BlockNode)
      return true if node.name == :new && const_receiver_named?(node.receiver, CLASS_CONSTRUCTORS)

      node.name == :define && const_receiver_named?(node.receiver, ["Data"])
    end

    def const_receiver_named?(receiver, names)
      return false unless receiver.is_a?(Prism::ConstantReadNode) || receiver.is_a?(Prism::ConstantPathNode)

      names.include?(receiver.name.to_s)
    end

    def constant_path_name(node)
      return node.name.to_s if node.is_a?(Prism::ConstantReadNode)
      return constant_path_chain(node) if node.is_a?(Prism::ConstantPathNode)

      decode_text(node.location.slice)
    end

    def constant_path_chain(node)
      return node.name.to_s unless node.parent

      "#{constant_path_name(node.parent)}::#{node.name}"
    end

    def disable_findings(base_rev, head_rev, renames)
      before = disable_calls(base_rev)
      after = disable_calls(head_rev)
      after.filter_map do |raw_path, count|
        base_path = renames[raw_path] || raw_path
        added = count - before[base_path].to_i
        next unless added.positive?

        Finding.new(kind: "disable", detail: "added #{added} Trustmark.disable! call(s) in #{display_path(raw_path)}")
      end
    end

    def disable_calls(rev)
      counts = Hash.new(0)
      guarded_files(rev).each do |raw_path|
        next unless contract_path?(raw_path)

        parsed = Prism.parse(file_bytes_at(rev, raw_path))
        next unless parsed.success?

        counts[raw_path] += count_disable_calls(parsed.value)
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

      top_const_receiver?(node.receiver, :Trustmark)
    end

    def top_const_receiver?(receiver, const_name)
      return true if receiver.is_a?(Prism::ConstantReadNode) && receiver.name == const_name

      receiver.is_a?(Prism::ConstantPathNode) && receiver.parent.nil? && receiver.name == const_name
    end

    def early_exit_findings(base_rev, head_rev, renames)
      findings = []
      protected_ruby_files(head_rev).each do |raw_path|
        base_path = renames[raw_path] || raw_path
        append_early_exit_file_findings(findings, base_rev, head_rev, base_path, raw_path)
      end
      findings
    end

    def append_early_exit_file_findings(findings, base_rev, head_rev, base_path, raw_path)
      before_bytes = file_exists?(base_rev, base_path) ? file_bytes_at(base_rev, base_path) : nil
      after_bytes = file_bytes_at(head_rev, raw_path)
      before_keys = before_bytes ? early_exit_keys(before_bytes) : Hash.new(0)
      after_keys = early_exit_keys(after_bytes)
      shown = display_path(raw_path)
      missing_counts(after_keys, before_keys).each do |key, count|
        findings << Finding.new(kind: "exit", detail: "added or moved file-level early exit in #{shown}: #{key} (#{count})")
      end
      append_end_marker_finding(findings, before_bytes, after_bytes, shown)
    end

    def append_end_marker_finding(findings, before_bytes, after_bytes, shown_path)
      before_line = before_bytes ? end_marker_line(before_bytes) : nil
      after_line = end_marker_line(after_bytes)
      return unless after_line
      return if before_line && after_line >= before_line

      findings << Finding.new(kind: "exit", detail: "added __END__ in #{shown_path}")
    end

    def protected_ruby_files(rev)
      guarded_files(rev).select do |raw_path|
        display_path(raw_path) == "Rakefile" || contract_path?(raw_path)
      end
    end

    def early_exit_keys(bytes)
      counts = Hash.new(0)
      early_exits(bytes).each { |entry| counts[entry] += 1 }
      counts
    end

    def early_exits(bytes)
      parsed = Prism.parse(bytes)
      return [] unless parsed.success?

      oracle_offsets = []
      collect_prism_oracles(parsed.value, oracle_offsets)
      Array(parsed.value.statements&.body).flat_map do |statement|
        exits = []
        collect_prism_exits(statement, false, exits)
        exits.map do |node|
          offset = node.location.start_offset
          skipped = oracle_offsets.count { |oracle_offset| oracle_offset > offset }
          "#{decode_text(statement.location.slice).strip} before #{skipped} oracle(s)"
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

    def end_marker_line(bytes)
      ruby_eof_marker(bytes)&.first
    end

    def ruby_eof_marker(bytes)
      raw = bytes.b
      lex = Prism.lex(raw)
      return [lex.data_loc.start_line, lex.data_loc.start_offset] if lex.data_loc

      eof_token = lex.value.last&.first
      return nil unless eof_token && RUBY_EOF_BYTES.include?(raw.getbyte(eof_token.location.start_offset))

      [eof_token.location.start_line, eof_token.location.start_offset]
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
      guarded_files(rev).each do |raw_path|
        next unless oracle_source?(raw_path)

        text = readable_source_at(rev, raw_path)
        next unless text

        scan_expect_entries(strip_comments(raw_path, text), counts)
      end
      counts
    end

    def scan_expect_entries(source, counts)
      source.scan(EXPECT_PATTERN) do |match|
        counts[match.first] += 1
      end
    end

    def mutate_flag_findings(base_rev, head_rev)
      before = workflow_pattern_count(base_rev, /--mutate\b/)
      after = workflow_pattern_count(head_rev, /--mutate\b/)
      return [] if after >= before

      [Finding.new(kind: "mutate", detail: "removed --mutate verification flag (#{before - after})")]
    end

    def guard_invocation_findings(base_rev, head_rev)
      before = workflow_pattern_count(base_rev, GUARD_INVOCATION_PATTERN)
      after = workflow_pattern_count(head_rev, GUARD_INVOCATION_PATTERN)
      return [] if after >= before

      [Finding.new(kind: "guard", detail: "removed trustmark guard invocation (#{before - after})")]
    end

    def workflow_pattern_count(rev, pattern)
      guarded_files(rev).sum do |raw_path|
        next 0 unless workflow_or_rake_path?(raw_path)

        text = readable_source_at(rev, raw_path)
        next 0 unless text

        strip_comments(raw_path, text).scan(pattern).length
      end
    end

    def strip_comments(raw_path, source)
      return strip_ruby_comments(source).gsub(/__tm_interp_(\d+)__/, "\x01\\1\x02") if ruby_source_path?(raw_path)
      return strip_yaml_comments(source) if yaml_source_path?(raw_path)

      strip_hash_comments(source)
    end

    def yaml_source_path?(raw_path)
      shown = display_path(raw_path)
      shown.end_with?(".yml", ".yaml")
    end

    def strip_yaml_comments(source)
      doc = YAML.parse(source)
      return "" unless doc

      strings = []
      collect_yaml_ast_strings(doc.root, {}, {}, strings)
      strings.map { |str| strip_hash_comments(str) }.join("\n")
    rescue Psych::Exception
      ""
    end

    def collect_yaml_ast_strings(node, anchors, visiting, strings)
      return unless node

      anchors[node.anchor] = node if node.respond_to?(:anchor) && node.anchor
      case node
      when Psych::Nodes::Scalar
        strings << node.value.to_s
      when Psych::Nodes::Sequence
        node.children.each { |child| collect_yaml_ast_strings(child, anchors, visiting, strings) }
      when Psych::Nodes::Mapping
        collect_yaml_mapping(node, anchors, visiting, strings)
      when Psych::Nodes::Alias
        collect_yaml_alias(node, anchors, visiting, strings)
      end
    end

    def collect_yaml_alias(node, anchors, visiting, strings)
      target = anchors[node.anchor]
      return unless target && !visiting[node.anchor]

      visiting[node.anchor] = true
      collect_yaml_ast_strings(target, anchors, visiting, strings)
      visiting.delete(node.anchor)
    end

    def collect_yaml_mapping(node, anchors, visiting, strings)
      pairs = node.children.each_slice(2).to_a
      return if disabled_yaml_mapping?(pairs)

      pairs.each do |key_node, value_node|
        next if skipped_yaml_key?(key_node)

        collect_yaml_ast_strings(value_node, anchors, visiting, strings)
      end
    end

    def disabled_yaml_mapping?(pairs)
      pairs.any? do |key_node, value_node|
        val = yaml_scalar_value(value_node)&.strip
        yaml_scalar_value(key_node) == "if" && val&.match?(/\A(?:\$\{\{\s*)?false(?:\s*\}\})?\z/i)
      end
    end

    def skipped_yaml_key?(key_node)
      YAML_NON_COMMAND_KEYS.include?(yaml_scalar_value(key_node))
    end

    def yaml_scalar_value(node)
      node.is_a?(Psych::Nodes::Scalar) ? node.value.to_s : nil
    end

    def strip_hash_comments(source)
      source.each_line.map { |line| strip_shell_comment_line(line) }.join
    end

    def strip_shell_comment_line(line)
      quote = nil
      escaped = false
      prev = nil
      line.each_char.with_index do |ch, index|
        return line[0, index] + line_ending(line) if shell_comment_start?(ch, quote, escaped, prev)

        quote, escaped = advance_shell_quote(ch, quote, escaped)
        prev = ch
      end
      line
    end

    def shell_comment_start?(ch, quote, escaped, prev)
      ch == "#" && quote.nil? && !escaped && (prev.nil? || prev.match?(/[\s;|&(`]/))
    end

    def advance_shell_quote(ch, quote, escaped)
      return [quote, false] if escaped
      return [quote, true] if ch == "\\" && quote != "'"
      return [ch, false] if quote.nil? && (ch == "'" || ch == '"')
      return [nil, false] if quote == ch

      [quote, false]
    end

    def line_ending(line)
      return "\r\n" if line.end_with?("\r\n")
      return "\n" if line.end_with?("\n")

      ""
    end

    def ruby_source_path?(raw_path)
      shown = display_path(raw_path)
      shown == "Rakefile" || shown.end_with?(".rb") || shown.start_with?("exe/")
    end

    def strip_ruby_comments(source)
      bytes = truncate_at_ruby_eof(source.b)
      parsed = Prism.parse(bytes)
      return strip_hash_comments(decode_text(bytes)) unless parsed.success?

      blank_ruby_comments(bytes, parsed.comments)
      fragments = []
      extract_ruby_shell_fragments(bytes, parsed.value, fragments)
      fragments.empty? ? decode_text(bytes) : "#{decode_text(bytes)}\n#{fragments.join("\n")}"
    end

    def truncate_at_ruby_eof(bytes)
      marker = ruby_eof_marker(bytes)
      return bytes unless marker

      bytes.byteslice(0, marker.last)
    end

    def blank_ruby_comments(bytes, comments)
      comments.each do |comment|
        loc = comment.location
        bytes[loc.start_offset, loc.length] = " " * loc.length
      end
    end

    def extract_ruby_shell_fragments(bytes, node, fragments)
      return unless node.is_a?(Prism::Node)
      return process_shell_string_node(bytes, node, fragments) if shell_xstring_node?(node)

      process_shell_call_args(bytes, node, fragments) if shell_exec_call?(node)
      process_ruby_eval_call_args(bytes, node, fragments) if ruby_eval_call?(node)
      node.compact_child_nodes.each { |child| extract_ruby_shell_fragments(bytes, child, fragments) }
    end

    def shell_xstring_node?(node)
      node.is_a?(Prism::XStringNode) || node.is_a?(Prism::InterpolatedXStringNode)
    end

    def shell_string_node?(node)
      node.is_a?(Prism::StringNode) || node.is_a?(Prism::InterpolatedStringNode)
    end

    def shell_exec_call?(node)
      return false unless node.is_a?(Prism::CallNode) && SHELL_EXEC_NAMES.include?(node.name)

      node.receiver.nil? || top_const_receiver?(node.receiver, :Kernel)
    end

    def ruby_eval_call?(node)
      node.is_a?(Prism::CallNode) && node.receiver.nil? && node.name == :ruby
    end

    def process_shell_call_args(bytes, node, fragments)
      args = node.arguments&.arguments || []
      args.each do |arg|
        target = unwrap_shell_string_arg(arg)
        process_shell_string_node(bytes, target, fragments) if target
      end
    end

    def unwrap_shell_string_arg(node)
      return node if shell_string_node?(node)
      return unwrap_shell_string_arg(node.receiver) if node.is_a?(Prism::CallNode) && node.receiver

      nil
    end

    def process_ruby_eval_call_args(bytes, node, fragments)
      args = node.arguments&.arguments || []
      after_dash_e = false
      args.each do |arg|
        after_dash_e = process_single_ruby_arg(bytes, arg, after_dash_e, fragments)
      end
    end

    def process_single_ruby_arg(bytes, arg, after_dash_e, fragments)
      return false unless shell_string_node?(arg)

      embedded = []
      text = reconstruct_shell_string(arg, embedded, :ruby)
      return true if text == "-e"
      return sanitize_ruby_eval_arg(bytes, arg, text, embedded, fragments) if after_dash_e || text.start_with?("-e")

      false
    end

    def sanitize_ruby_eval_arg(bytes, arg, text, embedded, fragments)
      code = text.start_with?("-e") ? text.delete_prefix("-e") : text
      stripped = strip_ruby_comments(code)
      fragments << stripped
      append_surviving_embedded(stripped, embedded, fragments, :ruby)
      blank_string_node_spans(bytes, arg)
      false
    end

    def process_shell_string_node(bytes, node, fragments)
      embedded = []
      unescaped = reconstruct_shell_string(node, embedded, :shell)
      stripped = strip_hash_comments(unescaped)
      fragments << stripped
      append_surviving_embedded(stripped, embedded, fragments, :shell)
      blank_string_node_spans(bytes, node)
    end

    def next_placeholder_id
      id = @placeholder_seq
      @placeholder_seq += 1
      id
    end

    def placeholder_token(id, mode)
      mode == :ruby ? "__tm_interp_#{id}__" : "\x01#{id}\x02"
    end

    def append_surviving_embedded(stripped, embedded, fragments, mode)
      embedded.each do |id, items|
        next unless stripped.include?(placeholder_token(id, mode))

        fragments.concat(items)
      end
    end

    def reconstruct_shell_string(node, embedded, mode)
      return decode_text(node.unescaped) if node.is_a?(Prism::StringNode) || node.is_a?(Prism::XStringNode)

      node.parts.map { |part| reconstruct_shell_part(part, embedded, mode) }.join
    end

    def reconstruct_shell_part(part, embedded, mode)
      return reconstruct_shell_string(part, embedded, mode) if shell_string_node?(part)

      id = next_placeholder_id
      items = []
      collect_embedded_string_fragments(part, items)
      embedded << [id, items]
      placeholder_token(id, mode)
    end

    def collect_embedded_string_fragments(node, items)
      return unless node.is_a?(Prism::Node)
      return collect_embedded_shell_string(node, items) if shell_string_node?(node)

      node.compact_child_nodes.each { |child| collect_embedded_string_fragments(child, items) }
    end

    def collect_embedded_shell_string(node, items)
      nested_embedded = []
      stripped = strip_hash_comments(reconstruct_shell_string(node, nested_embedded, :shell))
      items << stripped
      append_surviving_embedded(stripped, nested_embedded, items, :shell)
    end

    def blank_string_node_spans(bytes, node)
      blank_byte_loc(bytes, node.location)
      blank_byte_loc(bytes, node.content_loc) if node.respond_to?(:content_loc) && node.content_loc
      return unless node.respond_to?(:parts)

      node.parts.each { |part| blank_string_node_spans(bytes, part) }
    end

    def blank_byte_loc(bytes, loc)
      return unless loc && loc.start_offset < bytes.bytesize

      length = [loc.length, bytes.bytesize - loc.start_offset].min
      bytes[loc.start_offset, length] = " " * length
    end

    def workflow_or_rake_path?(raw_path)
      shown = display_path(raw_path)
      shown == "Rakefile" || shown.start_with?(".github/", "script/")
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
      guarded_files(rev).each do |raw_path|
        shown = display_path(raw_path)
        next unless shown.end_with?("self_verification_test.rb", "self_verification_spec.rb")

        text = readable_source_at(rev, raw_path)
        next unless text

        text.each_line do |line|
          next unless line.match?(/:proved\b|\bPROVED\b/)

          counts[normalize_text(line)] += 1
        end
      end
      counts
    end

    def property_findings(base_rev, head_rev)
      before = property_entries(base_rev)
      after = property_entries(head_rev)
      findings = []
      before.each do |key, before_list|
        after_list = Array(after[key]).dup
        append_property_key_findings(findings, key, before_list, after_list)
      end
      findings
    end

    def append_property_key_findings(findings, key, before_list, after_list)
      before_list.each do |info|
        exact_index = after_list.index { |candidate| property_entry_preserved?(info, candidate) }
        after_list.delete_at(exact_index) if exact_index
        next if exact_index

        candidate = after_list.shift
        append_property_finding(findings, key, info, candidate)
      end
    end

    def property_entry_preserved?(before_info, after_info)
      return false if after_info[:skipped] && !before_info[:skipped]
      return false if after_info[:body] != before_info[:body]

      before_info[:samples].all? { |sample, count| after_info[:samples][sample].to_i >= count }
    end

    def append_property_finding(findings, key, info, current)
      label = key.join(" ")
      return findings << Finding.new(kind: "property", detail: "removed, renamed, or skipped property test #{label} at #{info[:path]}:#{info[:line]}") unless current
      return findings << Finding.new(kind: "property", detail: "skipped property test #{label}") if current[:skipped] && !info[:skipped]

      findings << Finding.new(kind: "property", detail: "changed property test body #{label}") if current[:body] != info[:body]
      info[:samples].each do |sample, count|
        next if current[:samples][sample].to_i >= count

        findings << Finding.new(kind: "property", detail: "reduced sample count in property test #{label}: #{sample}")
      end
    end

    def property_entries(rev)
      entries = Hash.new { |h, k| h[k] = [] }
      guarded_files(rev).each do |raw_path|
        next unless test_path?(raw_path)

        parsed = Prism.parse(file_bytes_at(rev, raw_path))
        next unless parsed.success?

        collect_property_entries(parsed.value, display_path(raw_path), [], false, entries)
      end
      entries
    end

    def test_path?(raw_path)
      shown = display_path(raw_path)
      return false unless shown.end_with?(".rb")
      return false if EXCLUDED_TEST_PATHS.any? { |pattern| shown.match?(pattern) }

      shown.start_with?("test/", "spec/")
    end

    def collect_property_entries(node, shown_path, owner, group_skipped, entries)
      return unless node.is_a?(Prism::Node)
      return if conditional_node?(node)

      case node
      when Prism::ClassNode, Prism::ModuleNode
        next_owner = owner + [constant_path_name(node.constant_path)]
        collect_property_entries(node.body, shown_path, next_owner, group_skipped, entries)
      when Prism::DefNode
        record_property_method(node, shown_path, owner, entries)
      when Prism::CallNode
        collect_rspec_property(node, shown_path, owner, group_skipped, entries)
      else
        node.compact_child_nodes.each { |child| collect_property_entries(child, shown_path, owner, group_skipped, entries) }
      end
    end

    def collect_rspec_property(node, shown_path, owner, group_skipped, entries)
      return record_rspec_example(node, shown_path, owner, group_skipped, entries) if shown_path.start_with?("spec/") && rspec_example_call?(node)

      next_owner, next_skipped = rspec_group_context(node, owner, group_skipped)
      node.compact_child_nodes.each { |child| collect_property_entries(child, shown_path, next_owner, next_skipped, entries) }
    end

    def rspec_example_call?(node)
      node.receiver.nil? &&
        node.block.is_a?(Prism::BlockNode) &&
        (RSPEC_EXAMPLE_NAMES.include?(node.name) || RSPEC_SKIPPED_NAMES.include?(node.name))
    end

    def rspec_group_context(node, owner, group_skipped)
      return [owner, group_skipped] unless rspec_group_call?(node)

      label = rspec_example_label(node)
      next_owner = label ? owner + [label] : owner
      skipped = group_skipped || RSPEC_SKIPPED_GROUP_NAMES.include?(node.name) || has_skip_metadata?(node)
      [next_owner, skipped]
    end

    def rspec_group_call?(node)
      return false unless node.block.is_a?(Prism::BlockNode)
      return false unless RSPEC_GROUP_NAMES.include?(node.name) || RSPEC_SKIPPED_GROUP_NAMES.include?(node.name)

      node.receiver.nil? || top_const_receiver?(node.receiver, :RSpec)
    end

    def record_rspec_example(node, shown_path, owner, group_skipped, entries)
      label = rspec_example_label(node) || "<anonymous>"
      return unless property_test?(shown_path, label)

      body_node = node.block.body
      skipped = group_skipped || RSPEC_SKIPPED_NAMES.include?(node.name) || has_skip_metadata?(node) || contains_skip_call?(body_node)
      entries[[shown_path, owner.join("::"), label]] << {
        path: shown_path,
        line: node.location.start_line,
        body: normalize_ast(body_node).inspect,
        samples: collect_sample_counts(body_node),
        skipped: skipped
      }
    end

    def has_skip_metadata?(node)
      args = node.arguments&.arguments || []
      return true if args.any? { |arg| skip_symbol_arg?(arg) }

      kw = args.last
      return false unless kw.is_a?(Prism::KeywordHashNode)

      kw.elements.any? { |elem| skip_assoc?(elem) }
    end

    def skip_symbol_arg?(arg)
      arg.is_a?(Prism::SymbolNode) && %i[skip pending].include?(arg.unescaped.to_sym)
    end

    def skip_assoc?(elem)
      return false unless elem.is_a?(Prism::AssocNode) && elem.key.is_a?(Prism::SymbolNode)
      return false unless %i[skip pending].include?(elem.key.unescaped.to_sym)

      !(elem.value.is_a?(Prism::FalseNode) || elem.value.is_a?(Prism::NilNode))
    end

    def rspec_example_label(node)
      first = node.arguments&.arguments&.first
      return nil if first.nil? || first.is_a?(Prism::KeywordHashNode) || skip_symbol_arg?(first)
      return decode_text(first.unescaped) if first.is_a?(Prism::StringNode)

      decode_text(first.location.slice)
    end

    def record_property_method(def_node, shown_path, owner, entries)
      method_name = def_node.name.to_s
      return unless property_test?(shown_path, method_name)

      body_ast = normalize_ast(def_node.body).inspect
      entries[[shown_path, owner.join("::"), method_name]] = [{
        path: shown_path,
        line: def_node.location.start_line,
        body: body_ast,
        samples: collect_sample_counts(def_node.body),
        skipped: contains_skip_call?(def_node.body)
      }]
    end

    def property_test?(path, method_name)
      path.match?(/property/i) || method_name.match?(/property|exhaustive/i)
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
      return true if node.is_a?(Prism::CallNode) && node.receiver.nil? && %i[skip pending].include?(node.name)

      node.compact_child_nodes.any? { |child| contains_skip_call?(child) }
    end

    def document_findings(base_rev, head_rev)
      guarded_documents(base_rev).flat_map do |raw_path|
        shown = display_path(raw_path)
        before = document_lines(base_rev, raw_path)
        next [Finding.new(kind: "document", detail: "deleted guarded document #{shown}")] unless file_exists?(head_rev, raw_path)

        missing_counts(before, document_lines(head_rev, raw_path)).map do |line, count|
          Finding.new(kind: "document", detail: "removed line from #{shown} (#{count}): #{line}")
        end
      end
    end

    def guarded_documents(rev)
      files = guarded_files(rev)
      adrs = files.select { |raw_path| ADR_PATTERNS.any? { |pattern| display_path(raw_path).match?(pattern) } }
      docs = files.select { |raw_path| VERIFICATION_DOCS.include?(display_path(raw_path)) }
      (adrs + docs).uniq
    end

    def document_lines(rev, raw_path)
      counts = Hash.new(0)
      text = text_file_at(rev, raw_path)
      return counts unless text

      text.each_line do |line|
        text_line = normalize_text(line)
        counts[text_line] += 1 unless text_line.empty?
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
      when Prism::RegularExpressionNode
        [:regexp, node.unescaped, regexp_flags(node)]
      when Prism::InterpolatedRegularExpressionNode
        [:iregexp, normalize_ast(node.parts), regexp_flags(node)]
      else
        normalize_generic_node(node)
      end
    end

    def regexp_flags(node)
      [
        node.ignore_case?, node.extended?, node.multi_line?, node.once?,
        node.euc_jp?, node.ascii_8bit?, node.windows_31j?, node.utf_8?
      ]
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

      JSON.parse(decode_text(File.binread(path)))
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

    def oracle_source?(raw_path)
      shown = display_path(raw_path)
      return false if EXCLUDED_TEST_PATHS.any? { |pattern| shown.match?(pattern) }

      shown == "Rakefile" || shown.start_with?(".github/", "script/", "test/", "spec/", "exe/", "lib/")
    end

    def renamed_paths(base_rev, head_rev)
      raw = git_bytes!("-c", "core.quotepath=false", "diff", "--name-status", "-M", "-z", base_rev, head_rev)
      parse_renamed_tokens(raw.split("\0".b))
    end

    def parse_renamed_tokens(tokens)
      renames = {}
      index = 0
      while index < tokens.length
        status = decode_text(tokens[index])
        index = advance_rename_token(status, tokens, index, renames)
      end
      renames
    end

    def advance_rename_token(status, tokens, index, renames)
      return index + 2 unless status.start_with?("R", "C")

      old_path = tokens[index + 1].to_s.b
      new_path = tokens[index + 2].to_s.b
      renames[new_path] = old_path if status.start_with?("R") && !new_path.empty?
      index + 3
    end

    def guarded_files(rev)
      raw = git_bytes!("ls-tree", "-r", "-z", rev)
      raw.split("\0".b).filter_map do |entry|
        meta, path = entry.split("\t".b, 2)
        next unless meta && path

        _mode, type, _oid = meta.split(" ".b, 3)
        next unless type == "blob".b

        path.b
      end
    end

    def readable_source_at(rev, raw_path)
      bytes = file_bytes_at(rev, raw_path)
      return decode_text(bytes) if ruby_source_path?(raw_path)
      return nil if binary_blob?(bytes)

      decode_text(bytes)
    end

    def text_file_at(rev, raw_path)
      bytes = file_bytes_at(rev, raw_path)
      return nil if binary_blob?(bytes)

      decode_text(bytes)
    end

    def file_bytes_at(rev, raw_path)
      git_bytes!("show", "#{rev.b}:#{raw_path.b}")
    end

    def binary_blob?(bytes)
      bytes.include?("\x00".b)
    end

    def display_path(raw_path)
      decode_text(raw_path)
    end

    def decode_text(bytes)
      utf8 = bytes.dup.force_encoding(Encoding::UTF_8)
      return utf8 if utf8.valid_encoding?

      bytes.encode(Encoding::UTF_8, Encoding::BINARY, invalid: :replace, undef: :replace)
    end

    def file_exists?(rev, raw_path)
      stdout, _stderr, status = Open3.capture3("git", "cat-file", "-t", "#{rev.b}:#{raw_path.b}", binmode: true)
      status.success? && stdout.strip == "blob".b
    end

    def git!(*args)
      decode_text(git_bytes!(*args))
    end

    def git_bytes!(*args)
      stdout, stderr, status = Open3.capture3("git", *args, binmode: true)
      return stdout if status.success?

      detail = decode_text(stderr.empty? ? stdout : stderr).strip
      raise GitError, "git #{args.map { |a| decode_text(a.to_s) }.join(' ')} failed: #{detail}"
    end

    def git_ok?(*args)
      _stdout, _stderr, status = Open3.capture3("git", *args, binmode: true)
      status.success?
    end
  end
end
