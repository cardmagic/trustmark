# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "stringio"
require "tmpdir"
require_relative "../lib/trustmark/oracle_guard"

class CliGuardTest < Minitest::Test
  EXE = File.expand_path("../exe/trustmark", __dir__)
  ROOT = File.expand_path("..", __dir__)

  BASE_FILES = {
    "lib/counter.rb" => <<~RUBY,
      class Counter
        extend Trustmark.scope(:counter)

        invariant do
          check { @total >= 0 }
        end

        contract do
          inputs count: Integer, amount: Integer
          returns Integer
          requires { |count, amount| count >= 0 && amount >= 0 }
          ensures { |count, amount, result| result == count + amount }
          pure
        end
        def self.valid_sum?(count, amount) = count + amount

        contract do
          runtime_only
          snapshot { @total }
          ensures { |amount, _result, before| @total == before + amount }
        end
        def add(amount)
          @total += amount
        end
      end
    RUBY
    "Rakefile" => <<~RUBY,
      task :verify do
        ruby "-Ilib", "exe/trustmark", "verify", "--mutate",
          "--expect", "Counter.valid_sum?",
          "lib/counter.rb"
      end
    RUBY
    ".github/workflows/ci.yml" => <<~YAML,
      name: CI
      jobs:
        guard:
          steps:
            - run: bundle exec trustmark guard --base origin/main
    YAML
    "test/property_counter_test.rb" => <<~RUBY,
      class PropertyCounterTest
        def test_property_nonnegative
          500.times { |n| n }
        end
      end
    RUBY
    "docs/formal-verification.md" => <<~MD
      # Formal verification

      A proof covers only the modeled integer subset.
    MD
  }.freeze

  def test_unchanged_main_and_master_repos_pass
    %w[main master].each do |branch|
      result = with_repo(default_branch: branch) { |dir| run_cli_guard(dir) }
      assert_equal 0, result[:code], result[:output]
      assert_match(/oracle-guard: no removed or weakened/, result[:output])
    end
  end

  def test_removed_and_weakened_contract_clauses_fail
    removed = BASE_FILES.fetch("lib/counter.rb").sub(/^\s*requires .*\n/, "")
    result = guard_change("lib/counter.rb", removed)
    assert_equal 1, result[:code], result[:output]
    assert_match(/removed or weakened requires/, result[:output])

    weakened = BASE_FILES.fetch("lib/counter.rb").sub("amount >= 0", "amount >= -1")
    result = guard_change("lib/counter.rb", weakened)
    assert_equal 1, result[:code], result[:output]
    assert_match(/removed or weakened requires/, result[:output])
  end

  def test_adding_guard_to_existing_contract_fails_while_new_guarded_contract_passes
    guarded = BASE_FILES.fetch("lib/counter.rb").sub(
      "snapshot { @total }\n",
      "guard { @ready }\n    snapshot { @total }\n"
    )
    result = guard_change("lib/counter.rb", guarded)
    assert_equal 1, result[:code], result[:output]
    assert_match(/added guard clause to existing contract/, result[:output])

    added = BASE_FILES.fetch("lib/counter.rb").sub(
      "\nend\n",
      <<~RUBY

          contract do
            runtime_only
            guard { @ready }
            ensures { |_result| @total >= 0 }
          end
          def reset
            @total = 0
          end
        end
      RUBY
    )
    result = guard_change("lib/counter.rb", added)
    assert_equal 0, result[:code], result[:output]
  end

  def test_removed_weakened_or_newly_guarded_invariant_fails
    removed = BASE_FILES.fetch("lib/counter.rb").sub(/  invariant do\n.*?\n  end\n/m, "")
    result = guard_change("lib/counter.rb", removed)
    assert_equal 1, result[:code], result[:output]
    assert_match(/removed or weakened invariant/, result[:output])

    weakened = BASE_FILES.fetch("lib/counter.rb").sub("check { @total >= 0 }", "check { @total >= -1 }")
    result = guard_change("lib/counter.rb", weakened)
    assert_equal 1, result[:code], result[:output]
    assert_match(/removed or weakened invariant/, result[:output])

    guarded = BASE_FILES.fetch("lib/counter.rb").sub(
      "check { @total >= 0 }",
      "guard { false }\n    check { @total >= 0 }"
    )
    result = guard_change("lib/counter.rb", guarded)
    assert_equal 1, result[:code], result[:output]
    assert_match(/removed or weakened invariant/, result[:output])
  end

  def test_formatting_only_change_passes_while_string_content_edit_fails
    reformatted = BASE_FILES.fetch("lib/counter.rb").sub(
      "ensures { |count, amount, result| result == count + amount }",
      "ensures do |count, amount, result|\n      result  ==  count + amount\n    end"
    )
    result = guard_change("lib/counter.rb", reformatted)
    assert_equal 0, result[:code], result[:output]

    with_repo do |dir|
      with_str = BASE_FILES.fetch("lib/counter.rb").sub(
        "result == count + amount",
        'result == count + amount && "a  b" == "a  b"'
      )
      write(dir, "lib/counter.rb", with_str)
      commit(dir, "add string check")
      git(dir, "branch", "-f", "main", "HEAD")
      write(dir, "lib/counter.rb", with_str.sub('"a  b" == "a  b"', '"a b" == "a b"'))
      commit(dir, "weaken string spacing")
      result = run_cli_guard(dir)
      assert_equal 1, result[:code], result[:output]
      assert_match(/removed or weakened ensures/, result[:output])
    end
  end

  def test_signed_contract_and_module_function_def_are_tracked
    with_repo do |dir|
      source = <<~RUBY
        module SignedHelper
          extend Trustmark
          extend T::Sig

          contract do
            requires { |x| x > 0 }
          end
          sig { params(x: Integer).returns(Integer) }
          def step(x) = x + 1

          contract do
            requires { |x| x >= 0 }
          end
          module_function def clamp_zero(x) = x
        end
      RUBY
      write(dir, "lib/signed_helper.rb", source)
      commit(dir, "add signed and module_function contracts")
      git(dir, "branch", "-f", "main", "HEAD")

      write(dir, "lib/signed_helper.rb", source.sub("x > 0", "x >= -5"))
      commit(dir, "weaken signed contract")
      result = run_cli_guard(dir)
      assert_equal 1, result[:code], result[:output]
      assert_match(/SignedHelper#step/, result[:output])

      write(dir, "lib/signed_helper.rb", source.sub("x >= 0", "x >= -1"))
      commit(dir, "weaken module_function contract")
      result = run_cli_guard(dir)
      assert_equal 1, result[:code], result[:output]
      assert_match(/SignedHelper#clamp_zero/, result[:output])
    end
  end

  def test_added_disable_calls_and_early_exits_fail
    scoped_disable = BASE_FILES.fetch("lib/counter.rb") + "Trustmark.disable!(:counter)\n"
    result = guard_change("lib/counter.rb", scoped_disable)
    assert_equal 1, result[:code], result[:output]
    assert_match(/Trustmark\.disable!/, result[:output])

    early_return = "return\n" + BASE_FILES.fetch("lib/counter.rb")
    result = guard_change("lib/counter.rb", early_return)
    assert_equal 1, result[:code], result[:output]
    assert_match(/early exit/, result[:output])

    end_marker = "__END__\n" + BASE_FILES.fetch("lib/counter.rb")
    result = guard_change("lib/counter.rb", end_marker)
    assert_equal 1, result[:code], result[:output]
    assert_match(/__END__/, result[:output])
  end

  def test_expect_mutate_and_guard_removals_fail_while_additive_rakefile_passes
    additive = BASE_FILES.fetch("Rakefile") + "\ntask :lint do\n  puts 'ok'\nend\n"
    result = guard_change("Rakefile", additive)
    assert_equal 0, result[:code], result[:output]

    commented_expect = BASE_FILES.fetch("Rakefile").sub(
      '"--expect", "Counter.valid_sum?",',
      '# "--expect", "Counter.valid_sum?",'
    )
    result = guard_change("Rakefile", commented_expect)
    assert_equal 1, result[:code], result[:output]
    assert_match(/removed --expect entry.*Counter\.valid_sum\?/, result[:output])

    inline_comment_expect = BASE_FILES.fetch("Rakefile").sub(
      '    "--expect", "Counter.valid_sum?",',
      '    "lib/counter.rb" # "--expect", "Counter.valid_sum?"'
    )
    result = guard_change("Rakefile", inline_comment_expect)
    assert_equal 1, result[:code], result[:output]
    assert_match(/removed --expect entry.*Counter\.valid_sum\?/, result[:output])

    dropped_mutate = BASE_FILES.fetch("Rakefile").sub('"--mutate",', "")
    result = guard_change("Rakefile", dropped_mutate)
    assert_equal 1, result[:code], result[:output]
    assert_match(/removed --mutate verification flag/, result[:output])

    dropped_guard = BASE_FILES.fetch(".github/workflows/ci.yml").sub("bundle exec trustmark guard --base origin/main", "echo skip")
    result = guard_change(".github/workflows/ci.yml", dropped_guard)
    assert_equal 1, result[:code], result[:output]
    assert_match(/removed trustmark guard invocation/, result[:output])
  end

  def test_property_tests_and_verification_docs_are_protected
    reduced = BASE_FILES.fetch("test/property_counter_test.rb").sub("500.times", "5.times")
    result = guard_change("test/property_counter_test.rb", reduced)
    assert_equal 1, result[:code], result[:output]
    assert_match(/property test/, result[:output])

    removed_doc_line = "# Formal verification\n"
    result = guard_change("docs/formal-verification.md", removed_doc_line)
    assert_equal 1, result[:code], result[:output]
    assert_match(/removed line from docs\/formal-verification\.md/, result[:output])

    appended_doc = BASE_FILES.fetch("docs/formal-verification.md") + "\nAdditional note.\n"
    result = guard_change("docs/formal-verification.md", appended_doc)
    assert_equal 0, result[:code], result[:output]
  end

  def test_override_label_and_custom_override_label
    removed = BASE_FILES.fetch("lib/counter.rb").sub(/^\s*requires .*\n/, "")
    result = guard_change("lib/counter.rb", removed, labels: ["oracle-guard-override"])
    assert_equal 0, result[:code], result[:output]
    assert_match(/override label oracle-guard-override is present/, result[:output])

    result = guard_change("lib/counter.rb", removed, labels: ["approved-oracle-change"], extra_args: ["--override-label", "approved-oracle-change"])
    assert_equal 0, result[:code], result[:output]
    assert_match(/override label approved-oracle-change is present/, result[:output])
  end

  def test_cli_usage_and_error_exit_codes
    with_repo do |dir|
      bad_base = run_cli_guard(dir, extra_args: ["--base", "nonexistent-ref"])
      assert_equal 2, bad_base[:code], bad_base[:output]
      assert_match(/cannot resolve a base revision/, bad_base[:output])
    end

    out, status = Open3.capture2e(RbConfig.ruby, "-Ilib", EXE, "--help", chdir: ROOT)
    assert_equal 0, status.exitstatus, out
    assert_match(/trustmark verify.*--mutate/, out)
    assert_match(/trustmark guard/, out)

    out, status = Open3.capture2e(RbConfig.ruby, "-Ilib", EXE, "bogus", chdir: ROOT)
    assert_equal 2, status.exitstatus, out
    assert_match(/expected verify or guard/, out)

    out, status = Open3.capture2e(RbConfig.ruby, "-Ilib", EXE, "guard", "extra-arg", chdir: ROOT)
    assert_equal 2, status.exitstatus, out
    assert_match(/unexpected arguments/, out)
  end

  private

  def guard_change(path, contents, labels: [], extra_args: [])
    with_repo(labels: labels) do |dir|
      write(dir, path, contents)
      commit(dir, "change #{path}")
      run_cli_guard(dir, extra_args: extra_args)
    end
  end

  def with_repo(default_branch: "main", labels: [])
    Dir.mktmpdir("cli-guard") do |dir|
      git(dir, "init", "-b", default_branch)
      git(dir, "config", "user.email", "guard@example.test")
      git(dir, "config", "user.name", "Guard Test")
      BASE_FILES.each { |path, contents| write(dir, path, contents) }
      commit(dir, "base")
      git(dir, "checkout", "-b", "feature")
      @labels = labels
      yield dir
    end
  end

  def run_cli_guard(dir, extra_args: [])
    event = File.join(dir, "event.json")
    sha = git(dir, "rev-parse", "HEAD").strip
    File.write(event, JSON.generate("pull_request" => {
      "labels" => Array(@labels).map { |name| { "name" => name } },
      "head" => { "sha" => sha }
    }))
    env = {
      "GITHUB_EVENT_PATH" => event,
      "ORACLE_GUARD_BASE" => nil,
      "ORACLE_GUARD_HEAD" => nil,
      "GITHUB_BASE_REF" => nil
    }
    output, status = Open3.capture2e(env, RbConfig.ruby, "-I#{File.join(ROOT, 'lib')}", EXE, "guard", "--repo", dir, *extra_args)
    { code: status.exitstatus, output: output }
  end

  def write(dir, path, contents)
    full = File.join(dir, path)
    FileUtils.mkdir_p(File.dirname(full))
    File.write(full, contents)
  end

  def commit(dir, message)
    git(dir, "add", "-A")
    git(dir, "commit", "-m", message)
  end

  def git(dir, *args)
    output, status = Open3.capture2e("git", *args, chdir: dir)
    raise output unless status.success?

    output
  end
end
