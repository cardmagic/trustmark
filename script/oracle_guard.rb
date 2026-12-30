# frozen_string_literal: true

# Compare merge-base..HEAD and fail when a pull request removes or weakens
# Trustmark's correctness oracles. Stdlib and git only.

require "json"
require "open3"
require "set"

module OracleGuard
  OVERRIDE_LABEL = "oracle-guard-override"
  CONTRACT_ROOTS = %w[lib/ examples/ test/].freeze
  WEAKER_RESULTS = %w[unsupported unknown vacuous counterexample].freeze
  ADR_PATTERNS = [
    %r{\Adocs/adr/},
    %r{\Adocs/decisions/},
    %r{\Adocs/.*adr.*\.md\z}i
  ].freeze

  Finding = Struct.new(:kind, :detail, keyword_init: true)

  module_function

  def run(repo: Dir.pwd, base: nil, head: nil, labels: nil)
    Dir.chdir(repo) do
      head_rev = head || ENV["ORACLE_GUARD_HEAD"] || "HEAD"
      base_rev = resolve_base(base)
      merge_base = git!("merge-base", base_rev, head_rev).strip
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
    findings.concat(contract_findings(base_rev, head_rev))
    findings.concat(expect_findings(base_rev, head_rev))
    findings.concat(result_findings(base_rev, head_rev))
    findings.concat(property_findings(base_rev, head_rev))
    findings.concat(document_findings(base_rev, head_rev))
    findings
  end

  def contract_findings(base_rev, head_rev)
    before = contract_clauses(base_rev)
    after = contract_clauses(head_rev)
    missing_counts(before, after).map do |text, count|
      Finding.new(kind: "contract", detail: "removed or weakened contract clause (#{count}): #{text}")
    end
  end

  def contract_clauses(rev)
    counts = Hash.new(0)
    guarded_files(rev).each do |path|
      next unless CONTRACT_ROOTS.any? { |root| path.start_with?(root) }
      next unless path.end_with?(".rb")

      extract_clauses(file_at(rev, path)).each { |text| counts[text] += 1 }
    end
    counts
  end

  def extract_clauses(source)
    clauses = []
    scan_source(source) do |index, _char|
      next unless identifier_start?(source, index)

      keyword = source[index..][/\A(requires|ensures|pure)\b/]
      next unless keyword
      next if keyword == "pure" && pure_definition?(source, index)

      if keyword == "pure"
        clauses << "pure" unless source[index + 4] == "?"
        next
      end

      opener = source[index + keyword.length..][/\A\s*(\{|\bdo\b)/, 1]
      next unless opener

      block = read_block(source, index + keyword.length)
      clauses << normalize("#{keyword} #{block}") if block
    end
    clauses
  end

  def pure_definition?(source, index)
    prefix = source[0...index]
    prefix.match?(/(?:\bdef\s+|[.@])\z/)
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

      file_at(rev, path).scan(/--expect(?:\s*=\s*|\s+|["']\s*,\s*["'])["']?([A-Za-z0-9_:]+#[A-Za-z0-9_]+)["']?/) do |name|
        counts[name.first] += 1
      end
    end
    counts
  end

  def result_findings(base_rev, head_rev)
    before = proved_expectations(base_rev)
    after = proved_expectations(head_rev)
    findings = missing_counts(before, after).map do |text, count|
      Finding.new(kind: "result", detail: "removed or weakened proved expectation (#{count}): #{text}")
    end

    weaker_before = weaker_expectations(base_rev)
    weaker_after = weaker_expectations(head_rev)
    missing_counts(before, after).each_key do
      WEAKER_RESULTS.each do |status|
        gained = weaker_after[status].to_i - weaker_before[status].to_i
        next unless gained.positive?

        findings << Finding.new(
          kind: "result",
          detail: "proved expectation weakened to #{status.upcase}"
        )
      end
    end
    findings.uniq { |finding| finding.detail }
  end

  def proved_expectations(rev)
    counts = Hash.new(0)
    guarded_files(rev).each do |path|
      next unless result_oracle?(path)

      file_at(rev, path).each_line do |line|
        next unless line.match?(/:proved\b|\bPROVED\b/)
        next if line.match?(/UNSUPPORTED|UNKNOWN|VACUOUS|COUNTEREXAMPLE/)

        counts[normalize(line)] += 1
      end
    end
    counts
  end

  def weaker_expectations(rev)
    counts = Hash.new(0)
    guarded_files(rev).each do |path|
      next unless result_oracle?(path)

      file_at(rev, path).scan(/:(unsupported|unknown|vacuous|counterexample)\b|\b(UNSUPPORTED|UNKNOWN|VACUOUS|COUNTEREXAMPLE)\b/) do |symbol, constant|
        counts[(symbol || constant).downcase] += 1
      end
    end
    counts
  end

  def property_findings(base_rev, head_rev)
    before = property_methods(base_rev)
    after = property_methods(head_rev)
    findings = []

    before.each do |name, info|
      current = after[name]
      unless current
        findings << Finding.new(kind: "property", detail: "removed property test #{name} from #{info[:path]}")
        next
      end

      info[:samples].each do |sample, count|
        next if current[:samples][sample].to_i >= count

        findings << Finding.new(
          kind: "property",
          detail: "reduced sample count in property test #{name}: #{sample}"
        )
      end
    end
    findings
  end

  def property_methods(rev)
    methods = {}
    guarded_files(rev).each do |path|
      next unless path.start_with?("test/") && path.end_with?(".rb")

      source = file_at(rev, path)
      source.scan(/^\s*def (test_\w+)/) do |name|
        method_name = name.first
        next unless property_test?(path, method_name)

        body = method_body(source, method_name)
        methods[method_name] = { path: path, samples: sample_counts(body) }
      end
    end
    methods
  end

  def property_test?(path, method_name)
    path.match?(/property/i) || method_name.match?(/property|exhaustive/)
  end

  def method_body(source, method_name)
    start = source.index(/^\s*def #{Regexp.escape(method_name)}\b/)
    return "" unless start

    rest = source[start..]
    following = rest.index(/^\s*def test_/, 1)
    following ? rest[0...following] : rest
  end

  def sample_counts(body)
    counts = Hash.new(0)
    body.scan(/(\d+)\.times/) { |count| counts["#{count.first}.times"] += 1 }
    body.scan(/\((-?\d+)\.\.(-?\d+)\)/) do |low, high|
      span = high.to_i - low.to_i + 1
      counts["range #{low}..#{high} (#{span} samples)"] += 1
    end
    counts
  end

  def document_findings(base_rev, head_rev)
    paths = guarded_documents(base_rev)
    findings = []
    paths.each do |path|
      before = document_lines(base_rev, path)
      if !file_exists?(head_rev, path)
        findings << Finding.new(kind: "document", detail: "deleted guarded document #{path}")
        next
      end

      after = document_lines(head_rev, path)
      missing_counts(before, after).each do |line, count|
        findings << Finding.new(kind: "document", detail: "removed line from #{path} (#{count}): #{line}")
      end
    end
    findings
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

  def event_labels
    path = ENV["GITHUB_EVENT_PATH"]
    return [] if path.nil? || path.empty? || !File.file?(path)

    event = JSON.parse(File.read(path))
    Array(event.dig("pull_request", "labels")).map { |label| label["name"] }
  rescue JSON::ParserError
    []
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

  def oracle_source?(path)
    path == "Rakefile" || path.start_with?(".github/", "script/", "test/", "exe/", "lib/")
  end

  def result_oracle?(path)
    path == "Rakefile" || path.start_with?(".github/", "script/") || path.end_with?("self_verification_test.rb")
  end

  def normalize(text)
    text.gsub(/\s+/, " ").strip
  end

  def identifier_start?(source, index)
    return true if index.zero?

    source[index - 1] !~ /[A-Za-z0-9_]/
  end

  def scan_source(source)
    index = 0
    while index < source.length
      if source[index] == "#"
        index = source.index("\n", index) || source.length
        next
      end
      yield index, source[index]
      index += 1
    end
  end

  def skip_string(source, index)
    quote = source[index]
    index += 1
    while index < source.length
      if source[index] == "\\"
        index += 2
        next
      end
      return index + 1 if source[index] == quote

      index += 1
    end
    index
  end

  def read_block(source, index)
    index += 1 while index < source.length && source[index] =~ /\s/
    if source[index] == "{"
      read_braced(source, index)
    elsif source[index, 2] == "do" && source[index + 2] !~ /[A-Za-z0-9_]/
      read_do_block(source, index)
    end
  end

  def read_braced(source, index)
    depth = 0
    start = index
    while index < source.length
      char = source[index]
      if char == "#"
        index = source.index("\n", index) || source.length
        next
      end
      if char == "'" || char == "\""
        index = skip_string(source, index)
        next
      end
      depth += 1 if char == "{"
      depth -= 1 if char == "}"
      index += 1
      return source[start...index] if depth.zero?
    end
    nil
  end

  def read_do_block(source, index)
    start = index
    depth = 0
    scan_keywords(source, index) do |keyword, at|
      case keyword
      when "do", "def", "class", "module", "begin", "case", "while", "until", "for"
        depth += 1
      when "if", "unless"
        depth += 1 if block_keyword?(source, at)
      when "end"
        depth -= 1
        return source[start..at + 2] if depth.zero?
      end
    end
    nil
  end

  def block_keyword?(source, index)
    line_start = source.rindex("\n", index) || -1
    source[(line_start + 1)...index].strip.empty? || source[0...index].match?(/(?:;|\b(?:do|then))\s*\z/)
  end

  def scan_keywords(source, index)
    while index < source.length
      char = source[index]
      if char == "#"
        index = source.index("\n", index) || source.length
        next
      end
      if char == "'" || char == "\""
        index = skip_string(source, index)
        next
      end
      if identifier_start?(source, index) && (keyword = source[index..][/\A(do|def|class|module|begin|case|if|unless|while|until|for|end)\b/])
        yield keyword, index
        index += keyword.length
        next
      end
      index += 1
    end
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
