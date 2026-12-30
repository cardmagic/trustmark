# frozen_string_literal: true

# Compare merge-base..HEAD and fail when a pull request removes or weakens
# Trustmark's correctness oracles. Stdlib, Ripper, and git only.

require "json"
require "open3"
require "ripper"
require "set"

module OracleGuard
  OVERRIDE_LABEL = "oracle-guard-override"
  CONTRACT_ROOTS = %w[lib examples test].freeze
  GUARD_FILES = [
    "script/oracle_guard.rb",
    ".github/workflows/oracle-guard.yml",
    ".github/workflows/ci.yml"
  ].freeze
  EXCLUDED_TEST_PATHS = [
    %r{\Atest/oracle_guard_test\.rb\z},
    %r{\Atest/fixtures/oracle_guard/}
  ].freeze
  ADR_PATTERNS = [
    %r{\Adocs/adr/},
    %r{\Adocs/decisions/},
    %r{\Adocs/.*adr.*\.md\z}i
  ].freeze
  CLAUSE_NAMES = %w[inputs returns requires ensures pure].freeze

  Finding = Struct.new(:kind, :detail, keyword_init: true)

  module_function

  def run(repo: Dir.pwd, base: nil, head: nil, labels: nil)
    Dir.chdir(repo) do
      head_rev = head || ENV["ORACLE_GUARD_HEAD"] || "HEAD"
      base_rev = resolve_base(base)
      merge_base = git!("merge-base", base_rev, head_rev).strip
      merge_sha = git!("rev-parse", head_rev).strip
      puts "oracle-guard merge commit: #{merge_sha}"
      pr_head = event_head_sha
      puts "oracle-guard pull request head: #{pr_head}" if pr_head
      findings = compare(merge_base, head_rev)
      labels = labels.nil? ? event_labels : labels
      report(findings, labels)
    end
  end

  def resolve_base(explicit)
    candidates = [
      explicit,
      ENV["ORACLE_GUARD_BASE"],
      (ENV["GITHUB_BASE_REF"] && "origin/#{ENV["GITHUB_BASE_REF"]}"),
      ENV["GITHUB_BASE_REF"],
      "origin/main",
      "main"
    ].compact
    candidates.find { |ref| git_ok?("rev-parse", "--verify", ref) } || abort_missing_base(candidates)
  end

  def abort_missing_base(candidates)
    warn "oracle-guard: cannot resolve a base revision from #{candidates.join(", ")}"
    exit 2
  end

  def compare(base_rev, head_rev)
    findings = []
    findings.concat(guard_file_findings(base_rev, head_rev))
    findings.concat(contract_findings(base_rev, head_rev))
    findings.concat(rakefile_findings(base_rev, head_rev))
    findings.concat(disable_findings(base_rev, head_rev))
    findings.concat(early_exit_findings(base_rev, head_rev))
    findings.concat(expect_findings(base_rev, head_rev))
    findings.concat(result_findings(base_rev, head_rev))
    findings.concat(property_findings(base_rev, head_rev))
    findings.concat(document_findings(base_rev, head_rev))
    findings
  end

  def guard_file_findings(base_rev, head_rev)
    return [] unless file_exists?(base_rev, "script/oracle_guard.rb")

    GUARD_FILES.filter_map do |path|
      next unless file_exists?(base_rev, path)
      next if file_exists?(head_rev, path) && file_at(base_rev, path) == file_at(head_rev, path)

      Finding.new(kind: "guard", detail: "changed guard file #{path}")
    end
  end

  def contract_findings(base_rev, head_rev)
    before = contracts_at(base_rev)
    after = contracts_at(head_rev)
    findings = []

    before[:named].each do |key, clauses|
      current = after[:named][key]
      unless current
        findings << Finding.new(kind: "contract", detail: "removed or moved contract #{format_key(key)}")
        next
      end

      missing_clause_records(clauses, current).each do |clause|
        findings << Finding.new(
          kind: "contract",
          detail: "removed or weakened #{clause[:display]} on #{format_key(key)} at #{clause[:location]}"
        )
      end
    end

    findings.concat(anonymous_contract_findings(before[:anonymous], after[:anonymous]))
    findings
  end

  def contracts_at(rev)
    contracts = { named: {}, anonymous: [] }
    guarded_files(rev).each do |path|
      next unless contract_path?(path)

      source = file_at(rev, path)
      sexp = Ripper.sexp(source)
      unless sexp
        contracts[:named][["parse", path, "", false]] = [{ ast: "parse error", display: "parse error", location: path }]
        next
      end

      area = path.split("/").first
      collect_contracts(sexp, path, area, [], false, contracts, source)
    end
    contracts
  end

  def contract_path?(path)
    return false unless path.end_with?(".rb")
    return false if EXCLUDED_TEST_PATHS.any? { |pattern| path.match?(pattern) }

    CONTRACT_ROOTS.include?(path.split("/").first)
  end

  def collect_contracts(node, path, area, owner, singleton, contracts, source)
    return unless node.is_a?(Array)
    return if conditional?(node)

    case node[0]
    when :program, :bodystmt
      collect_contracts(node[1], path, area, owner, singleton, contracts, source)
    when :class, :module
      name = const_name(node[1])
      collect_statement_list(body_statements(node[3] || node[2]), path, area, owner + [name], false, contracts, source)
    when :sclass
      collect_statement_list(body_statements(node[2]), path, area, owner, true, contracts, source)
    when :method_add_block
      if anonymous_class_block?(node)
        collect_statement_list(block_statements(node[2]), path, area, owner + ["anonymous"], singleton, contracts, source)
      else
        node.each { |child| collect_contracts(child, path, area, owner, singleton, contracts, source) }
      end
    when Array
      node.each { |child| collect_contracts(child, path, area, owner, singleton, contracts, source) }
    else
      node.each { |child| collect_contracts(child, path, area, owner, singleton, contracts, source) if child.is_a?(Array) }
    end
  end

  def collect_statement_list(statements, path, area, owner, singleton, contracts, source)
    pending = nil
    Array(statements).each do |statement|
      if contract_statement?(statement)
        pending = clause_counts(statement, source, path)
        next
      end

      method = method_definition(statement, singleton)
      if method && pending
        store_contract(contracts, area, path, owner, method[:name], method[:singleton], pending)
        pending = nil
      end

      collect_contracts(statement, path, area, owner, singleton, contracts, source)
    end

    return unless pending

    store_contract(contracts, area, path, owner, "", singleton, pending)
  end

  def store_contract(contracts, area, path, owner, method, singleton, clauses)
    owner_name = owner.join("::")
    record = {
      path: path,
      method: method,
      singleton: singleton,
      clauses: clauses,
      fingerprint: clauses.map { |clause| clause[:ast] }.sort.join("\n")
    }
    if owner.last == "anonymous" || owner_name.empty?
      contracts[:anonymous] << record
    else
      contracts[:named][[area, owner_name, method, singleton]] = clauses
    end
  end

  def anonymous_contract_findings(before, after)
    before_groups = anonymous_groups(before)
    after_groups = anonymous_groups(after)
    unmatched_before = before_groups.keys - after_groups.keys
    unmatched_after = after_groups.keys - before_groups.keys

    unmatched_before.each do |path|
      renamed = unmatched_after.find do |candidate|
        after_groups[candidate] == before_groups[path] && rename_keeps_discovery?(path, candidate)
      end
      if renamed
        unmatched_after.delete(renamed)
        before_groups.delete(path)
        after_groups.delete(renamed)
      end
    end

    findings = []
    before_groups.each do |path, counts|
      current = after_groups[path] || Hash.new(0)
      missing_counts(counts, current).each do |fingerprint, count|
        sample = before.find { |record| record[:path] == path && record[:fingerprint] == fingerprint }
        location = sample ? sample[:clauses].first&.dig(:location) || path : path
        findings << Finding.new(
          kind: "contract",
          detail: "removed or moved anonymous contract in #{path} at #{location} (#{count})"
        )
      end
    end
    findings
  end

  def rename_keeps_discovery?(before_path, after_path)
    return false unless before_path.split("/").first == after_path.split("/").first
    return false unless discovered_test?(before_path) == discovered_test?(after_path)

    true
  end

  def discovered_test?(path)
    path.match?(%r{\Atest/.+_test\.rb\z})
  end

  def anonymous_groups(records)
    records.each_with_object(Hash.new { |hash, path| hash[path] = Hash.new(0) }) do |record, groups|
      groups[record[:path]]["#{record[:method]}:#{record[:singleton]}:#{record[:fingerprint]}"] += 1
    end
  end

  def missing_clause_records(before, after)
    remaining = after.map { |clause| clause[:ast] }
    before.select do |clause|
      index = remaining.index(clause[:ast])
      if index
        remaining.delete_at(index)
        false
      else
        true
      end
    end
  end

  def contract_statement?(node)
    call_name(node) == "contract" && block_node(node)
  end

  def clause_counts(contract_node, source, path)
    block_statements(block_node(contract_node)).filter_map do |statement|
      next if conditional?(statement)

      name = call_name(statement)
      next unless CLAUSE_NAMES.include?(name)

      line = node_line(statement) || 1
      {
        ast: normalize_sexp(statement),
        display: "#{name} #{clause_source(source, line)}",
        location: "#{path}:#{line}"
      }
    end
  end

  def clause_source(source, line)
    lines = source.lines
    text = lines[line - 1].to_s.strip
    text = "#{text} ..." if text.end_with?("do", "{")
    text
  end

  def conditional?(node)
    node.is_a?(Array) && %i[if unless if_mod unless_mod ifop unlessop while until while_mod until_mod case].include?(node[0])
  end

  def node_line(node)
    case node
    when Array
      return node[2][0] if node[0].is_a?(Symbol) && node[0].to_s.start_with?("@") && node[2].is_a?(Array)

      node.each do |child|
        line = node_line(child)
        return line if line
      end
    end
    nil
  end

  def method_definition(node, singleton)
    return unless node.is_a?(Array)

    case node[0]
    when :def
      { name: ident_name(node[1]), singleton: singleton }
    when :defs
      { name: ident_name(node[3]), singleton: true }
    end
  end

  def rakefile_findings(base_rev, head_rev)
    return [] unless file_exists?(base_rev, "Rakefile")
    return [] if file_exists?(head_rev, "Rakefile") && file_at(base_rev, "Rakefile") == file_at(head_rev, "Rakefile")

    [Finding.new(kind: "rakefile", detail: "changed Rakefile; any Rakefile change requires the override")]
  end

  def early_exit_findings(base_rev, head_rev)
    findings = []
    protected_ruby_files(head_rev).each do |path|
      before = file_exists?(base_rev, path) ? early_exit_keys(file_at(base_rev, path)) : Hash.new(0)
      after = early_exit_keys(file_at(head_rev, path))
      missing_counts(after, before).each do |key, count|
        findings << Finding.new(kind: "exit", detail: "added or moved file-level early exit in #{path}: #{key} (#{count})")
      end
    end

    protected_ruby_files(base_rev).each do |path|
      next unless file_exists?(head_rev, path)

      before_line = end_marker_line(file_at(base_rev, path))
      after_line = end_marker_line(file_at(head_rev, path))
      next unless after_line
      next if before_line && after_line >= before_line

      findings << Finding.new(kind: "exit", detail: "added __END__ above existing code in #{path}")
    end
    findings
  end

  def protected_ruby_files(rev)
    guarded_files(rev).select do |path|
      path == "Rakefile" || (path.end_with?(".rb") && %w[lib/ test/ examples/].any? { |root| path.start_with?(root) })
    end
  end

  def early_exit_keys(source)
    counts = Hash.new(0)
    early_exits(source).each { |entry| counts[entry] += 1 }
    counts
  end

  def early_exits(source)
    sexp = Ripper.sexp(source)
    return [] unless sexp

    oracle_lines = []
    collect_oracle_lines(sexp, oracle_lines)
    exits = []
    collect_early_exits(sexp, false, exits)
    lines = file_level_exit_lines(source)
    exits.each_with_index.map do |node, index|
      line = node_line(node) || lines[index] || 1
      before = oracle_lines.count { |oracle_line| oracle_line < line }
      "#{normalize_sexp(node)} before #{before} oracle(s)"
    end
  end

  def file_level_exit_lines(source)
    stack = []
    lines = []
    Ripper.lex(source).each do |(lineno, _), event, token|
      if event == :on_kw && %w[class module def begin if unless case while until for do].include?(token)
        stack << token
      elsif event == :on_kw && token == "end"
        stack.pop
      elsif event == :on_lbrace
        stack << "brace"
      elsif event == :on_rbrace
        stack.pop if stack.last == "brace"
      end

      next if stack.any? { |frame| %w[def do brace].include?(frame) }
      next unless (event == :on_kw && token == "return") || (%w[exit exit! abort].include?(token) && %i[on_ident on_kw].include?(event))

      lines << lineno
    end
    lines
  end

  def collect_early_exits(node, inside_scope, exits)
    return unless node.is_a?(Array)

    case node[0]
    when :def, :defs, :do_block, :brace_block, :lambda
      return
    when :return, :return0
      exits << node unless inside_scope
      return
    end

    if !inside_scope && %w[exit exit! abort].include?(exit_call_name(node))
      exits << node
      return
    end

    node.each { |child| collect_early_exits(child, inside_scope, exits) if child.is_a?(Array) }
  end

  def exit_call_name(node)
    return unless node.is_a?(Array)

    case node[0]
    when :method_add_arg, :method_add_block
      exit_call_name(node[1])
    when :call, :command_call
      ident_name(node[3])
    when :fcall, :vcall, :command
      ident_name(node[1])
    end
  end

  def collect_oracle_lines(node, lines)
    return unless node.is_a?(Array)

    case node[0]
    when :class, :module, :def, :defs
      lines << (node_line(node) || 1)
    when :method_add_block
      lines << (node_line(node) || 1) if call_name(node) == "contract"
    end
    node.each { |child| collect_oracle_lines(child, lines) if child.is_a?(Array) }
  end

  def end_marker_line(source)
    source.lines.index { |line| line.match?(/\A__END__\r?\n?\z/) }&.+(1)
  end

  def disable_findings(base_rev, head_rev)
    before = disable_calls(base_rev)
    after = disable_calls(head_rev)
    findings = []
    after.each do |path, count|
      added = count - before[path].to_i
      next unless added.positive?

      findings << Finding.new(kind: "disable", detail: "added #{added} Trustmark.disable! call(s) in #{path}")
    end
    findings
  end

  def disable_calls(rev)
    counts = Hash.new(0)
    guarded_files(rev).each do |path|
      next unless contract_path?(path)

      sexp = Ripper.sexp(file_at(rev, path))
      next unless sexp

      walk_nodes(sexp) do |node|
        counts[path] += 1 if disable_call?(node)
      end
    end
    counts
  end

  def disable_call?(node)
    return false unless node.is_a?(Array)

    case node[0]
    when :command_call
      trustmark_receiver?(node[1]) && ident_name(node[3]) == "disable!"
    when :method_add_arg
      disable_call?(node[1])
    when :call
      trustmark_receiver?(node[1]) && ident_name(node[3]) == "disable!"
    else
      false
    end
  end

  def trustmark_receiver?(node)
    node.is_a?(Array) && %i[var_ref top_const_ref].include?(node[0]) && ident_name(node[1]) == "Trustmark"
  end

  def rakefile_wiring(rev)
    source = file_at(rev, "Rakefile")
    sexp = Ripper.sexp(source)
    return empty_wiring.merge(parse_error: true) unless sexp

    expects = Hash.new(0)
    verify_self = false
    default_verify_self = false
    walk_nodes(sexp) do |node|
      task = task_node(node)
      next unless task

      args = command_args(task)
      if verify_self_task?(args, node)
        verify_self = true
        live_expect_names(node).each { |name| expects[name] += 1 }
      end
      default_verify_self = true if default_depends_on_verify_self?(args)
    end
    { verify_self: verify_self, default_verify_self: default_verify_self, expects: expects }
  end

  def empty_wiring
    { verify_self: false, default_verify_self: false, expects: Hash.new(0) }
  end

  def task_node(node)
    return unless node.is_a?(Array)

    call = node[0] == :method_add_block ? node[1] : node
    return call if call.is_a?(Array) && call[0] == :command && ident_name(call[1]) == "task"
  end

  def verify_self_task?(args, node)
    args.any? { |arg| symbol_name(arg) == "verify_self" } || normalize_sexp(node).include?("verify_self")
  end

  def default_depends_on_verify_self?(args)
    args.any? do |arg|
      next false unless arg.is_a?(Array) && arg[0] == :bare_assoc_hash

      Array(arg[1]).any? do |assoc|
        label = assoc[1]
        label_name = label.is_a?(Array) ? label[1].to_s.delete_suffix(":") : ""
        label_name == "default" && normalize_sexp(assoc[2]).include?("verify_self")
      end
    end
  end

  def live_expect_names(node)
    names = []
    strings = []
    walk_nodes(node) do |child|
      strings << string_content(child) if string_content(child)
    end
    strings.each_with_index do |text, index|
      names << strings[index + 1] if text == "--expect" && strings[index + 1]
      names << text.split.last if text.start_with?("--expect ")
    end
    names.compact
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
      next if path == "Rakefile"
      next unless oracle_source?(path)

      file_at(rev, path).each_line do |line|
        next if line.match?(/\A\s*#/)

        line.scan(/--expect(?:\s*=\s*|\s+|["']\s*,\s*["'])["']?([A-Za-z0-9_:]+#[A-Za-z0-9_]+)["']?/) do |name|
          counts[name.first] += 1
        end
      end
    end
    counts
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
      next unless path.end_with?("self_verification_test.rb")

      file_at(rev, path).each_line do |line|
        next unless line.match?(/:proved\b|\bPROVED\b/)

        counts[normalize(line)] += 1
      end
    end
    counts
  end

  def property_findings(base_rev, head_rev)
    before = property_methods(base_rev)
    after = property_methods(head_rev)
    findings = []

    before.each do |key, info|
      current = after[key]
      unless current
        findings << Finding.new(kind: "property", detail: "removed, renamed, or skipped property test #{key.join(" ")} at #{info[:path]}:#{info[:line]}")
        next
      end
      if current[:skipped]
        findings << Finding.new(kind: "property", detail: "skipped property test #{key.join(" ")}")
        next
      end
      if current[:body] != info[:body]
        findings << Finding.new(kind: "property", detail: "changed property test body #{key.join(" ")}")
      end
      info[:samples].each do |sample, count|
        next if current[:samples][sample].to_i >= count

        findings << Finding.new(kind: "property", detail: "reduced sample count in property test #{key.join(" ")}: #{sample}")
      end
    end
    findings
  end

  def property_methods(rev)
    methods = {}
    guarded_files(rev).each do |path|
      next unless path.start_with?("test/") && path.end_with?(".rb")
      next if EXCLUDED_TEST_PATHS.any? { |pattern| path.match?(pattern) }

      sexp = Ripper.sexp(file_at(rev, path))
      next unless sexp

      collect_property_methods(sexp, path, [], methods)
    end
    methods
  end

  def collect_property_methods(node, path, owner, methods)
    return unless node.is_a?(Array)
    return if conditional?(node)

    case node[0]
    when :class, :module
      name = const_name(node[1])
      collect_property_methods(node[3] || node[2], path, owner + [name], methods)
    when :def
      method_name = ident_name(node[1])
      if property_test?(path, method_name)
        body = normalize_sexp(node[3])
        methods[[path, owner.join("::"), method_name]] = {
          path: path,
          line: node_line(node),
          body: body,
          samples: sample_counts(body),
          skipped: body.match?(/\bskip\b/)
        }
      end
    else
      node.each { |child| collect_property_methods(child, path, owner, methods) if child.is_a?(Array) }
    end
  end

  def property_test?(path, method_name)
    path.match?(/property/i) || method_name.match?(/property|exhaustive/)
  end

  def sample_counts(body)
    counts = Hash.new(0)
    body.scan(/@int", "([0-9_]+)"/).flatten.each { |literal| counts[literal.delete("_")] += 1 }
    body.scan(/(\d+)\.times/) { |count| counts["#{count.first}.times"] += 1 }
    counts
  end

  def document_findings(base_rev, head_rev)
    guarded_documents(base_rev).flat_map do |path|
      before = document_lines(base_rev, path)
      unless file_exists?(head_rev, path)
        next [Finding.new(kind: "document", detail: "deleted guarded document #{path}")]
      end

      missing_counts(before, document_lines(head_rev, path)).map do |line, count|
        Finding.new(kind: "document", detail: "removed line from #{path} (#{count}): #{line}")
      end
    end
  end

  def guarded_documents(rev)
    files = guarded_files(rev)
    adr = files.select { |path| ADR_PATTERNS.any? { |pattern| path.match?(pattern) } }
    return adr unless adr.empty?

    files.include?("docs/verification.md") ? ["docs/verification.md"] : []
  end

  def document_lines(rev, path)
    counts = Hash.new(0)
    file_at(rev, path).each_line do |line|
      text = normalize(line)
      counts[text] += 1 unless text.empty?
    end
    counts
  end

  def missing_counts(before, after)
    before.each_with_object({}) do |(key, count), missing|
      remaining = count - after[key].to_i
      missing[key] = remaining if remaining.positive?
    end
  end

  def report(findings, labels)
    if findings.empty?
      puts "oracle-guard: no removed or weakened contracts, proofs, property tests, or verification limits."
      return 0
    end

    puts "oracle-guard: flagged items:"
    findings.each { |finding| puts "- #{finding.detail}" }

    if labels.include?(OVERRIDE_LABEL)
      puts "oracle-guard: override label #{OVERRIDE_LABEL} is present; the flagged items are allowed."
      return 0
    end

    puts "oracle-guard failed. A maintainer can apply the label #{OVERRIDE_LABEL} after an explicit decision on this change."
    1
  end

  def event_head_sha
    path = ENV["GITHUB_EVENT_PATH"]
    return if path.nil? || path.empty? || !File.file?(path)

    event = JSON.parse(File.read(path))
    event.dig("pull_request", "head", "sha")
  rescue JSON::ParserError
    nil
  end

  def event_labels
    path = ENV["GITHUB_EVENT_PATH"]
    return [] if path.nil? || path.empty? || !File.file?(path)

    event = JSON.parse(File.read(path))
    Array(event.dig("pull_request", "labels")).map { |label| label["name"] }
  rescue JSON::ParserError
    []
  end

  def format_key(key)
    area, owner, method, singleton = key
    "#{area} #{owner}#{singleton ? "." : "#"}#{method}"
  end

  def body_statements(node)
    return [] unless node.is_a?(Array)
    return Array(node[1]) if node[0] == :bodystmt

    node
  end

  def block_node(node)
    return unless node.is_a?(Array) && node[0] == :method_add_block

    node[2]
  end

  def block_statements(block)
    return [] unless block.is_a?(Array)

    case block[0]
    when :do_block
      body_statements(block[2])
    when :brace_block
      Array(block[2])
    else
      []
    end
  end

  def anonymous_class_block?(node)
    call = node[1]
    call = call[1] if call.is_a?(Array) && call[0] == :method_add_arg
    return false unless call.is_a?(Array)

    if %i[fcall vcall command].include?(call[0])
      return %w[class_eval module_eval instance_eval].include?(ident_name(call[1]))
    end
    return false unless %i[call command_call].include?(call[0])

    receiver = call[1]
    method = ident_name(call[3])
    constructor = receiver.is_a?(Array) && receiver[0] == :var_ref && %w[Class Module].include?(ident_name(receiver[1])) && method == "new"
    constructor || %w[class_eval module_eval instance_eval].include?(method)
  end

  def call_name(node)
    return unless node.is_a?(Array)

    case node[0]
    when :method_add_block
      call_name(node[1])
    when :method_add_arg
      call_name(node[1])
    when :command, :command_call, :fcall, :vcall
      ident_name(node[1])
    when :vcall
      ident_name(node[1])
    end
  end

  def command_args(node)
    args = node[2]
    return [] unless args.is_a?(Array) && args[0] == :args_add_block

    Array(args[1])
  end

  def const_name(node)
    return node unless node.is_a?(Array)

    case node[0]
    when :const_ref, :top_const_ref, :var_ref
      ident_name(node[1])
    when :const_path_ref
      "#{const_name(node[1])}::#{ident_name(node[2])}"
    else
      normalize_sexp(node)
    end
  end

  def ident_name(node)
    node.is_a?(Array) ? node[1].to_s : node.to_s
  end

  def symbol_name(node)
    return unless node.is_a?(Array)

    if node[0] == :symbol_literal
      ident_name(node[1][1])
    elsif node[0] == :symbol
      ident_name(node[1])
    end
  end

  def string_content(node)
    return unless node.is_a?(Array) && node[0] == :string_literal

    content = node[1]
    return unless content.is_a?(Array) && content[0] == :string_content

    parts = content[1..].select { |part| part.is_a?(Array) && part[0] == :@tstring_content }
    parts.map { |part| part[1] }.join
  end

  def normalize_sexp(node)
    case node
    when Array
      if node[0].is_a?(Symbol) && node[0].to_s.start_with?("@")
        [node[0], node[1]].inspect
      else
        node.map { |child| normalize_sexp(child) }.inspect
      end
    else
      node.inspect
    end
  end

  def walk_nodes(node, &block)
    yield node
    return unless node.is_a?(Array)

    node.each { |child| walk_nodes(child, &block) if child.is_a?(Array) }
  end

  def normalize(text)
    text.gsub(/\s+/, " ").strip
  end

  def oracle_source?(path)
    path.start_with?(".github/", "script/", "test/", "exe/", "lib/")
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
    raise "git #{args.join(" ")} failed: #{output}" unless status.success?

    output
  end

  def git_ok?(*args)
    _output, status = Open3.capture2e("git", *args)
    status.success?
  end
end

if $PROGRAM_NAME == __FILE__
  exit OracleGuard.run
end
