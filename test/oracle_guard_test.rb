# frozen_string_literal: true

require "minitest/autorun"
require "fileutils"
require "json"
require "open3"
require "tmpdir"

class OracleGuardTest < Minitest::Test
  SCRIPT = File.expand_path("../script/oracle_guard.rb", __dir__)

  BASE_FILES = {
    "examples/counts.rb" => <<~RUBY,
      class TrainingCounts
        extend Trustmark
        contract do
          requires { |count, amount| count >= 0 && amount >= 0 }
          ensures { |count, amount, result| result == count + amount }
          pure
        end
        def train(count, amount) = count + amount
      end
    RUBY
    "lib/trustmark/runtime.rb" => <<~RUBY,
      module Trustmark
        def requires(&predicate) = predicate
      end
    RUBY
    "Rakefile" => <<~RUBY,
      task :verify_self do
        ruby "exe/trustmark", "verify", "--expect", "TrainingCounts#train", "examples/counts.rb"
      end
    RUBY
    "test/self_verification_test.rb" => <<~RUBY,
      assert_equal :proved, result.status
    RUBY
    "test/adversarial_test.rb" => <<~RUBY,
      class AdversarialTest
        def test_exhaustive_small_domain_agrees_with_executed_ruby
          (-3..3).each { |x| x }
        end

        def test_other
          true
        end
      end
    RUBY
    "test/property_addition_test.rb" => <<~RUBY,
      class PropertyAdditionTest
        def test_property_addition_is_commutative
          100.times { |n| n }
        end
      end
    RUBY
    "docs/verification.md" => <<~MD
      # Verification model

      The verifier does not prove general Ruby.
      A proof is not a claim about a whole program.
    MD
  }.freeze

  def test_removed_contract_clause_fails
    result = guard_change("examples/counts.rb", BASE_FILES.fetch("examples/counts.rb").sub(/^\s*requires .*\n/, ""))
    refute result[:status], result[:output]
    assert_match(/requires \{ \|count, amount\| count >= 0 && amount >= 0 \}/, result[:output])
    assert_match(/oracle-guard-override/, result[:output])
  end

  def test_weakened_contract_clause_fails
    weakened = BASE_FILES.fetch("examples/counts.rb").sub("amount >= 0", "amount >= -1")
    result = guard_change("examples/counts.rb", weakened)
    refute result[:status], result[:output]
    assert_match(/weakened|removed/i, result[:output])
    assert_match(/requires/, result[:output])
  end

  def test_moved_contract_clause_passes
    moved = BASE_FILES.fetch("examples/counts.rb").sub(/^\s*requires .*\n/, "")
    result = with_repo do |dir|
      write(dir, "examples/moved.rb", "requires { |count, amount| count >= 0 && amount >= 0 }\n")
      write(dir, "examples/counts.rb", moved)
      commit(dir, "move clause")
      run_guard(dir)
    end
    assert result[:status], result[:output]
  end

  def test_added_contract_clause_passes
    added = BASE_FILES.fetch("examples/counts.rb").sub("pure\n", "requires { |count, amount| amount < 100 }\n    pure\n")
    result = guard_change("examples/counts.rb", added)
    assert result[:status], result[:output]
  end

  def test_override_label_allows_a_removed_clause
    result = guard_change(
      "examples/counts.rb",
      BASE_FILES.fetch("examples/counts.rb").sub(/^\s*requires .*\n/, ""),
      labels: ["oracle-guard-override"]
    )
    assert result[:status], result[:output]
    assert_match(/oracle-guard-override/, result[:output])
    assert_match(/requires/, result[:output])
  end

  def test_removed_expect_entry_fails
    result = guard_change("Rakefile", "task :verify_self do\nend\n")
    refute result[:status], result[:output]
    assert_match(/TrainingCounts#train/, result[:output])
  end

  def test_proved_expectation_weakened_to_unsupported_fails
    result = guard_change("test/self_verification_test.rb", "assert_equal :unsupported, result.status\n")
    refute result[:status], result[:output]
    assert_match(/proved/i, result[:output])
  end

  def test_removed_property_method_fails
    reduced = BASE_FILES.fetch("test/property_addition_test.rb").sub(/def test_property_addition_is_commutative.*?end\n/m, "")
    result = guard_change("test/property_addition_test.rb", reduced)
    refute result[:status], result[:output]
    assert_match(/test_property_addition_is_commutative/, result[:output])
  end

  def test_reduced_property_sample_count_fails
    reduced = BASE_FILES.fetch("test/property_addition_test.rb").sub("100.times", "10.times")
    result = guard_change("test/property_addition_test.rb", reduced)
    refute result[:status], result[:output]
    assert_match(/100/, result[:output])
  end

  def test_reduced_exhaustive_domain_fails
    reduced = BASE_FILES.fetch("test/adversarial_test.rb").sub("(-3..3)", "(-1..1)")
    result = guard_change("test/adversarial_test.rb", reduced)
    refute result[:status], result[:output]
    assert_match(/exhaustive|sample|domain/i, result[:output])
  end

  def test_removed_verification_limit_line_fails
    reduced = BASE_FILES.fetch("docs/verification.md").sub("The verifier does not prove general Ruby.\n", "")
    result = guard_change("docs/verification.md", reduced)
    refute result[:status], result[:output]
    assert_match(/docs\/verification\.md/, result[:output])
    assert_match(/does not prove general Ruby/, result[:output])
  end

  def test_unchanged_tree_passes
    result = with_repo { |dir| run_guard(dir) }
    assert result[:status], result[:output]
  end

  private

  def guard_change(path, contents, labels: [])
    with_repo(labels: labels) do |dir|
      write(dir, path, contents)
      commit(dir, "change #{path}")
      run_guard(dir)
    end
  end

  def with_repo(labels: [])
    Dir.mktmpdir("oracle-guard") do |dir|
      git(dir, "init", "-b", "main")
      git(dir, "config", "user.email", "oracle@example.test")
      git(dir, "config", "user.name", "Oracle Guard")
      BASE_FILES.each { |path, contents| write(dir, path, contents) }
      commit(dir, "base")
      git(dir, "checkout", "-b", "change")
      @labels = labels
      yield dir
    end
  end

  def run_guard(dir)
    env = {
      "ORACLE_GUARD_BASE" => "main",
      "ORACLE_GUARD_HEAD" => "HEAD"
    }
    if @labels
      event = File.join(dir, "event.json")
      File.write(event, JSON.generate("pull_request" => { "labels" => @labels.map { |name| { "name" => name } } }))
      env["GITHUB_EVENT_PATH"] = event
    end
    output, status = Open3.capture2e(env, RbConfig.ruby, SCRIPT, chdir: dir)
    { status: status.success?, output: output }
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
