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
          inputs count: Integer, amount: Integer
          returns Integer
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
      task default: [:test, :verify_self]
    RUBY
    "test/self_verification_test.rb" => <<~RUBY,
      assert_equal :proved, result.status
    RUBY
    "test/adversarial_test.rb" => <<~RUBY,
      class AdversarialTest
        def test_exhaustive_small_domain_agrees_with_executed_ruby
          bodies = ["x + 1", "x - 1"]
          (-3..3).each { |x| bodies }
        end

        def test_other
          true
        end
      end
    RUBY
    "test/property_addition_test.rb" => <<~RUBY,
      class PropertyAdditionTest
        def test_property_addition_is_commutative
          1_000.times { |n| n }
        end
      end
    RUBY
    "docs/verification.md" => <<~MD,
      # Verification model

      The verifier does not prove general Ruby.
      A proof is not a claim about a whole program.
    MD
    "script/oracle_guard.rb" => "puts 'base guard'\n",
    ".github/workflows/oracle-guard.yml" => "name: oracle-guard\n",
    ".github/workflows/ci.yml" => "name: CI\n"
  }.freeze

  def test_removed_contract_clause_fails
    source = BASE_FILES.fetch("examples/counts.rb").sub(/^\s*requires .*\n/, "")
    assert_flagged guard_change("examples/counts.rb", source), /requires/
  end

  def test_weakened_contract_clause_fails
    source = BASE_FILES.fetch("examples/counts.rb").sub("amount >= 0", "amount >= -1")
    assert_flagged guard_change("examples/counts.rb", source), /requires|weakened|removed/
  end

  def test_moved_contract_to_another_file_passes
    result = with_repo do |dir|
      write(dir, "examples/moved.rb", BASE_FILES.fetch("examples/counts.rb"))
      write(dir, "examples/counts.rb", "class TrainingCounts\nend\n")
      commit(dir, "move contract")
      run_guard(dir)
    end
    assert result[:status], result[:output]
  end

  def test_added_contract_clause_passes
    source = BASE_FILES.fetch("examples/counts.rb").sub("pure\n", "requires { |count, amount| amount < 100 }\n    pure\n")
    result = guard_change("examples/counts.rb", source)
    assert result[:status], result[:output]
  end

  def test_whitespace_only_contract_change_passes
    source = BASE_FILES.fetch("examples/counts.rb").sub("amount >= 0", "amount  >=  0")
    result = guard_change("examples/counts.rb", source)
    assert result[:status], result[:output]
  end

  def test_override_label_allows_a_removed_clause
    source = BASE_FILES.fetch("examples/counts.rb").sub(/^\s*requires .*\n/, "")
    result = guard_change("examples/counts.rb", source, labels: ["oracle-guard-override"])
    assert result[:status], result[:output]
    assert_match(/oracle-guard-override/, result[:output])
  end

  def test_clause_moved_into_heredoc_fails
    assert_deactivated <<~RUBY
      class TrainingCounts
        extend Trustmark
        TEXT = <<~CLAUSE
          requires { |count, amount| count >= 0 && amount >= 0 }
        CLAUSE
        contract do
          inputs count: Integer, amount: Integer
          returns Integer
          ensures { |count, amount, result| result == count + amount }
          pure
        end
        def train(count, amount) = count + amount
      end
    RUBY
  end

  def test_clause_moved_into_string_fails
    source = BASE_FILES.fetch("examples/counts.rb").sub(
      "requires { |count, amount| count >= 0 && amount >= 0 }",
      'note = "requires { |count, amount| count >= 0 && amount >= 0 }"'
    )
    assert_flagged guard_change("examples/counts.rb", source), /requires/
  end

  def test_clause_moved_after_end_fails
    source = BASE_FILES.fetch("examples/counts.rb").sub(/^\s*requires .*\n/, "") + <<~RUBY
      __END__
      requires { |count, amount| count >= 0 && amount >= 0 }
    RUBY
    assert_flagged guard_change("examples/counts.rb", source), /requires/
  end

  def test_clause_moved_into_block_comment_fails
    source = BASE_FILES.fetch("examples/counts.rb").sub(
      /^\s*requires .*\n/,
      "=begin\n    requires { |count, amount| count >= 0 && amount >= 0 }\n=end\n"
    )
    assert_flagged guard_change("examples/counts.rb", source), /requires/
  end

  def test_clause_nested_under_if_false_fails
    source = BASE_FILES.fetch("examples/counts.rb").sub(
      /^\s*requires .*\n/,
      "    if false\n      requires { |count, amount| count >= 0 && amount >= 0 }\n    end\n"
    )
    assert_flagged guard_change("examples/counts.rb", source), /requires/
  end

  def test_contract_moved_to_another_method_fails
    source = BASE_FILES.fetch("examples/counts.rb").sub("def train", "def other")
    assert_flagged guard_change("examples/counts.rb", source), /train|method|contract/
  end

  def test_contract_moved_to_test_directory_fails
    result = with_repo do |dir|
      write(dir, "test/counts_contract.rb", BASE_FILES.fetch("examples/counts.rb"))
      write(dir, "examples/counts.rb", "class TrainingCounts\nend\n")
      commit(dir, "move contract to test")
      run_guard(dir)
    end
    assert_flagged result, /train|examples|test|contract/
  end

  def test_contract_wrapper_turned_into_unused_heredoc_fails
    assert_deactivated <<~RUBY
      class TrainingCounts
        extend Trustmark
        UNUSED = <<~CONTRACT
          contract do
            inputs count: Integer, amount: Integer
            returns Integer
            requires { |count, amount| count >= 0 && amount >= 0 }
            ensures { |count, amount, result| result == count + amount }
            pure
          end
        CONTRACT
        def train(count, amount) = count + amount
      end
    RUBY
  end

  def test_removed_inputs_or_returns_fails
    source = BASE_FILES.fetch("examples/counts.rb").sub(/^\s*inputs .*\n/, "").sub(/^\s*returns .*\n/, "")
    assert_flagged guard_change("examples/counts.rb", source), /inputs|returns/
  end

  def test_commented_expect_in_rakefile_fails
    source = BASE_FILES.fetch("Rakefile").sub(
      'ruby "exe/trustmark", "verify", "--expect", "TrainingCounts#train", "examples/counts.rb"',
      'ruby "exe/trustmark", "verify", "examples/counts.rb" # "--expect", "TrainingCounts#train"'
    )
    assert_flagged guard_change("Rakefile", source), /Rakefile/
  end

  def test_default_task_dropping_verify_self_fails
    source = BASE_FILES.fetch("Rakefile").sub("task default: [:test, :verify_self]", "task default: [:test]")
    assert_flagged guard_change("Rakefile", source), /Rakefile/
  end

  def test_removed_expect_entry_fails
    assert_flagged guard_change("Rakefile", "task default: [:test]\n"), /Rakefile/
  end

  def test_proved_expectation_weakened_to_unsupported_fails
    assert_flagged guard_change("test/self_verification_test.rb", "assert_equal :unsupported, result.status\n"), /proved/i
  end

  def test_removed_property_method_fails
    source = "class PropertyAdditionTest\nend\n"
    assert_flagged guard_change("test/property_addition_test.rb", source), /test_property_addition_is_commutative/
  end

  def test_reduced_property_sample_count_fails
    source = BASE_FILES.fetch("test/property_addition_test.rb").sub("1_000.times", "1.times")
    assert_flagged guard_change("test/property_addition_test.rb", source), /1_000|sample|property|test_property/
  end

  def test_reduced_exhaustive_domain_fails
    source = BASE_FILES.fetch("test/adversarial_test.rb").sub("(-3..3)", "(-1..1)")
    assert_flagged guard_change("test/adversarial_test.rb", source), /exhaustive|sample|domain|body|property|-3/
  end

  def test_trimmed_exhaustive_bodies_fails
    source = BASE_FILES.fetch("test/adversarial_test.rb").sub('bodies = ["x + 1", "x - 1"]', 'bodies = ["x + 1"]')
    assert_flagged guard_change("test/adversarial_test.rb", source), /exhaustive|body|property/
  end

  def test_skipped_property_test_fails
    source = BASE_FILES.fetch("test/adversarial_test.rb").sub(
      "def test_exhaustive_small_domain_agrees_with_executed_ruby\n",
      "def test_exhaustive_small_domain_agrees_with_executed_ruby\n    skip\n"
    )
    assert_flagged guard_change("test/adversarial_test.rb", source), /skip|exhaustive|property/
  end

  def test_renamed_property_file_fails
    result = with_repo do |dir|
      FileUtils.mv(File.join(dir, "test/property_addition_test.rb"), File.join(dir, "test/renamed_property_test.rb"))
      commit(dir, "rename property file")
      run_guard(dir)
    end
    assert_flagged result, /property_addition_test|rename|property/
  end

  def test_guard_fixture_does_not_hide_property_deletion
    result = with_repo do |dir|
      write(dir, "test/oracle_guard_test.rb", <<~'RUBY')
        FIXTURE = <<~FIXTURE
          def test_exhaustive_small_domain_agrees_with_executed_ruby
            (-3..3).each { |x| x }
          end
        FIXTURE
      RUBY
      write(dir, "test/adversarial_test.rb", "class AdversarialTest\n  def test_other\n    true\n  end\nend\n")
      commit(dir, "delete real property test")
      run_guard(dir)
    end
    assert_flagged result, /exhaustive/
  end

  def test_changed_guard_script_fails
    assert_flagged guard_change("script/oracle_guard.rb", "exit 0\n"), /oracle_guard\.rb|guard script/
  end

  def test_changed_guard_workflow_fails
    assert_flagged guard_change(".github/workflows/oracle-guard.yml", "name: oracle-guard\n# changed\n"), /oracle-guard\.yml|workflow/
  end

  def test_changed_ci_workflow_fails
    assert_flagged guard_change(".github/workflows/ci.yml", "name: CI\n# changed\n"), /ci\.yml|workflow/
  end

  def test_removed_verification_limit_line_fails
    source = BASE_FILES.fetch("docs/verification.md").sub("The verifier does not prove general Ruby.\n", "")
    assert_flagged guard_change("docs/verification.md", source), /docs\/verification\.md/
  end

  def test_unchanged_tree_passes
    result = with_repo { |dir| run_guard(dir) }
    assert result[:status], result[:output]
    assert_match(/oracle-guard merge commit: [0-9a-f]{40}/, result[:output])
    assert_match(/oracle-guard pull request head: [0-9a-f]{40}/, result[:output])
  end

  def test_rakefile_verify_command_replaced_with_puts_fails
    source = BASE_FILES.fetch("Rakefile").sub(/ruby .*/, 'puts "skip verify"')
    assert_flagged guard_change("Rakefile", source), /Rakefile/
  end

  def test_rakefile_next_at_top_of_verify_self_fails
    source = BASE_FILES.fetch("Rakefile").sub("task :verify_self do\n", "task :verify_self do\n  next\n")
    assert_flagged guard_change("Rakefile", source), /Rakefile/
  end

  def test_rakefile_expect_moved_to_unused_array_fails
    source = <<~RUBY
      EXPECTS = ["--expect", "TrainingCounts#train"]
      task :verify_self do
        ruby "exe/trustmark", "verify", "examples/counts.rb"
      end
      task default: [:test, :verify_self]
    RUBY
    assert_flagged guard_change("Rakefile", source), /Rakefile/
  end

  def test_rakefile_verify_self_under_if_false_fails
    source = "if false\n#{BASE_FILES.fetch("Rakefile")}end\n"
    assert_flagged guard_change("Rakefile", source), /Rakefile/
  end

  def test_rakefile_default_dropping_tests_fails
    source = BASE_FILES.fetch("Rakefile").sub("task default: [:test, :verify_self]", "task default: [:verify_self]")
    assert_flagged guard_change("Rakefile", source), /Rakefile/
  end

  def test_added_trustmark_disable_fails
    source = BASE_FILES.fetch("examples/counts.rb") + "Trustmark.disable!\n"
    assert_flagged guard_change("examples/counts.rb", source), /disable!/
  end

  def test_class_wrapped_in_if_false_fails
    source = "if false\n#{BASE_FILES.fetch("examples/counts.rb")}end\n"
    assert_flagged guard_change("examples/counts.rb", source), /train|contract|requires/
  end

  def test_property_method_wrapped_in_if_false_fails
    source = BASE_FILES.fetch("test/adversarial_test.rb").sub(
      "  def test_exhaustive_small_domain_agrees_with_executed_ruby\n",
      "  if false\n  def test_exhaustive_small_domain_agrees_with_executed_ruby\n"
    ).sub("  end\n\n  def test_other", "  end\n  end\n\n  def test_other")
    assert_flagged guard_change("test/adversarial_test.rb", source), /exhaustive/
  end

  def test_removed_anonymous_contract_fails
    result = with_repo do |dir|
      write(dir, "test/runtime_test.rb", <<~RUBY)
        class RuntimeTest
          def test_one
            klass = Class.new do
              extend Trustmark
              contract do
                requires { |value| value > 0 }
              end
              def call(value) = value
            end
          end
        end
      RUBY
      write(dir, "test/other_runtime_test.rb", <<~RUBY)
        class OtherRuntimeTest
          def test_two
            klass = Class.new do
              extend Trustmark
              contract do
                requires { |value| value > 1 }
              end
              def call(value) = value
            end
          end
        end
      RUBY
      commit(dir, "add anonymous contracts")
      git(dir, "branch", "-f", "main", "HEAD")
      write(dir, "test/runtime_test.rb", "class RuntimeTest\nend\n")
      commit(dir, "remove one anonymous contract")
      run_guard(dir)
    end
    assert_flagged result, /runtime_test\.rb|anonymous|call/
  end

  def test_multiline_ensures_body_edit_fails
    source = BASE_FILES.fetch("examples/counts.rb").sub(
      "ensures { |count, amount, result| result == count + amount }",
      "ensures do |count, amount, result|\n      result == count + amount\n    end"
    )
    with_base_override("examples/counts.rb", source) do |dir|
      write(dir, "examples/counts.rb", source.sub("result == count + amount", "true"))
      commit(dir, "weaken multiline ensures")
      assert_flagged run_guard(dir), /ensures|true|counts\.rb/
    end
  end

  def test_postcondition_operator_change_fails
    source = BASE_FILES.fetch("examples/counts.rb").sub(
      "ensures { |count, amount, result| result == count + amount }",
      "ensures do |count, amount, result|\n      result == count + amount && result >= count\n    end"
    )
    with_base_override("examples/counts.rb", source) do |dir|
      write(dir, "examples/counts.rb", source.sub("&&", "||"))
      commit(dir, "weaken operator")
      assert_flagged run_guard(dir), /ensures|counts\.rb/
    end
  end

  def test_string_content_edit_fails
    source = BASE_FILES.fetch("examples/counts.rb").sub(
      "result == count + amount",
      'result == count + amount && "two  spaces" == "two  spaces"'
    )
    with_base_override("examples/counts.rb", source) do |dir|
      write(dir, "examples/counts.rb", source.sub('"two  spaces" == "two  spaces"', '"two spaces" == "two spaces"'))
      commit(dir, "change string spacing")
      assert_flagged run_guard(dir), /ensures|counts\.rb/
    end
  end

  def test_comment_before_anonymous_contract_passes
    result = anonymous_repo do |dir|
      original = File.read(File.join(dir, "test/runtime_test.rb"))
      write(dir, "test/runtime_test.rb", "# comment\n#{original}")
      commit(dir, "add comment")
      run_guard(dir)
    end
    assert result[:status], result[:output]
  end

  def test_renamed_anonymous_contract_file_passes
    result = anonymous_repo do |dir|
      FileUtils.mv(File.join(dir, "test/runtime_test.rb"), File.join(dir, "test/renamed_runtime_test.rb"))
      commit(dir, "rename anonymous contract file")
      run_guard(dir)
    end
    assert result[:status], result[:output]
  end

  def test_weakened_class_new_parent_contract_fails
    with_block_contract_repo do |dir|
      path = File.join(dir, "test/runtime_test.rb")
      write(dir, "test/runtime_test.rb", File.read(path).sub("ensures { |x, result| result == x + 1 }", "ensures { true }"))
      commit(dir, "weaken Class.new(parent) contract")
      assert_flagged run_guard(dir), /runtime_test\.rb|anonymous|ensures/
    end
  end

  def test_deleted_class_eval_contract_fails
    with_block_contract_repo do |dir|
      path = File.join(dir, "test/runtime_test.rb")
      source = File.read(path).sub(/contract do\n\s*ensures \{ \|result\| result == 1 \}\n\s*end\n/, "")
      write(dir, "test/runtime_test.rb", source)
      commit(dir, "delete class_eval contract")
      assert_flagged run_guard(dir), /runtime_test\.rb|anonymous|ensures/
    end
  end

  def test_comment_above_class_new_block_passes
    with_block_contract_repo do |dir|
      path = File.join(dir, "test/runtime_test.rb")
      write(dir, "test/runtime_test.rb", File.read(path).sub("child = Class.new(parent) do", "# harmless\n    child = Class.new(parent) do"))
      commit(dir, "comment above Class.new")
      result = run_guard(dir)
      assert result[:status], result[:output]
    end
  end

  def test_anonymous_contract_file_renamed_out_of_test_discovery_fails
    result = anonymous_repo do |dir|
      FileUtils.mv(File.join(dir, "test/runtime_test.rb"), File.join(dir, "test/runtime_disabled.rb"))
      commit(dir, "rename out of discovery")
      run_guard(dir)
    end
    assert_flagged result, /runtime_test\.rb|anonymous/
  end

  def test_anonymous_contract_file_moved_to_examples_fails
    result = anonymous_repo do |dir|
      FileUtils.mkdir_p(File.join(dir, "examples"))
      FileUtils.mv(File.join(dir, "test/runtime_test.rb"), File.join(dir, "examples/runtime_test.rb"))
      commit(dir, "move anonymous contracts to examples")
      run_guard(dir)
    end
    assert_flagged result, /runtime_test\.rb|anonymous/
  end

  def test_top_level_return_before_adversarial_class_fails
    source = "return\n#{BASE_FILES.fetch("test/adversarial_test.rb")}"
    assert_flagged guard_change("test/adversarial_test.rb", source), /early exit|adversarial_test/
  end

  def test_end_marker_above_test_class_fails
    source = "__END__\n#{BASE_FILES.fetch("test/adversarial_test.rb")}"
    assert_flagged guard_change("test/adversarial_test.rb", source), /__END__|adversarial_test/
  end

  def test_kernel_exit_before_adversarial_class_fails
    source = "Kernel.exit\n#{BASE_FILES.fetch("test/adversarial_test.rb")}"
    assert_flagged guard_change("test/adversarial_test.rb", source), /early exit|adversarial_test/
  end

  def test_process_exit_before_adversarial_class_fails
    source = "Process.exit\n#{BASE_FILES.fetch("test/adversarial_test.rb")}"
    assert_flagged guard_change("test/adversarial_test.rb", source), /early exit|adversarial_test/
  end

  def test_return_in_top_level_else_branch_fails
    source = "if false\nelse\n  return\nend\n#{BASE_FILES.fetch("test/adversarial_test.rb")}"
    assert_flagged guard_change("test/adversarial_test.rb", source), /early exit|adversarial_test/
  end

  def test_renamed_file_with_end_marker_fails
    result = with_repo do |dir|
      FileUtils.mv(File.join(dir, "test/self_verification_test.rb"), File.join(dir, "test/x_self_verification_test.rb"))
      write(dir, "test/x_self_verification_test.rb", "__END__\n#{BASE_FILES.fetch("test/self_verification_test.rb")}")
      commit(dir, "rename and hide self verification")
      run_guard(dir)
    end
    assert_flagged result, /__END__|x_self_verification_test/
  end

  def test_renamed_file_with_return_fails
    result = with_repo do |dir|
      FileUtils.mv(File.join(dir, "test/self_verification_test.rb"), File.join(dir, "test/x_self_verification_test.rb"))
      write(dir, "test/x_self_verification_test.rb", "return\n#{BASE_FILES.fetch("test/self_verification_test.rb")}")
      commit(dir, "rename and return")
      run_guard(dir)
    end
    assert_flagged result, /early exit|x_self_verification_test/
  end

  def test_changed_return_condition_fails
    with_repo do |dir|
      original = BASE_FILES.fetch("test/adversarial_test.rb")
      write(dir, "test/adversarial_test.rb", "#{original}return if ENV[\"SKIP\"]\n")
      commit(dir, "add conditional return")
      git(dir, "branch", "-f", "main", "HEAD")
      write(dir, "test/adversarial_test.rb", "#{original}return if true\n")
      commit(dir, "change return condition")
      assert_flagged run_guard(dir), /early exit|return if true|adversarial_test/
    end
  end

  def test_runtime_return_moved_past_endless_def_and_modifier_if_fails
    with_repo do |dir|
      original = <<~RUBY
        class RuntimeTest
          def test_one
            true
          end
        end
        def helper = 1
        helper if false
        return
      RUBY
      write(dir, "test/runtime_test.rb", original)
      commit(dir, "add trailing return")
      git(dir, "branch", "-f", "main", "HEAD")
      write(dir, "test/runtime_test.rb", "return\n#{original.sub(/\nreturn\n\z/, "\n")}")
      commit(dir, "move return to the top")
      assert_flagged run_guard(dir), /early exit|runtime_test/
    end
  end

  def test_trailing_return_moved_to_top_fails
    with_repo do |dir|
      original = BASE_FILES.fetch("test/adversarial_test.rb")
      write(dir, "test/adversarial_test.rb", "#{original}return\n")
      commit(dir, "add trailing return")
      git(dir, "branch", "-f", "main", "HEAD")
      write(dir, "test/adversarial_test.rb", "return\n#{original}")
      commit(dir, "move return before the test class")
      assert_flagged run_guard(dir), /early exit|adversarial_test/
    end
  end

  def test_exit_inside_method_or_block_passes
    source = BASE_FILES.fetch("test/adversarial_test.rb").sub("true\n", "exit\n").sub("class AdversarialTest\n", "at_exit { exit }\nclass AdversarialTest\n")
    result = guard_change("test/adversarial_test.rb", source)
    assert result[:status], result[:output]
  end

  def test_return_inside_method_passes
    source = BASE_FILES.fetch("test/adversarial_test.rb").sub("true\n", "return true\n")
    result = guard_change("test/adversarial_test.rb", source)
    assert result[:status], result[:output]
  end

  def test_weakened_receiverless_class_eval_contract_fails
    with_repo do |dir|
      write(dir, "test/runtime_test.rb", <<~RUBY)
        class RuntimeTest
          def test_eval
            class_eval do
              contract do
                ensures { |x, result| result == x }
              end
              def call(x) = x
            end
          end
        end
      RUBY
      commit(dir, "add receiverless class_eval contract")
      git(dir, "branch", "-f", "main", "HEAD")
      path = File.join(dir, "test/runtime_test.rb")
      write(dir, "test/runtime_test.rb", File.read(path).sub("ensures { |x, result| result == x }", "ensures { true }"))
      commit(dir, "weaken receiverless class_eval contract")
      assert_flagged run_guard(dir), /runtime_test\.rb|anonymous|ensures/
    end
  end

  def test_top_level_trustmark_disable_fails
    source = BASE_FILES.fetch("examples/counts.rb") + "::Trustmark.disable!\n"
    assert_flagged guard_change("examples/counts.rb", source), /disable!/
  end

  def test_removed_clause_diagnostic_prints_file_line_and_source
    source = BASE_FILES.fetch("examples/counts.rb").sub(/^\s*requires .*\n/, "")
    result = guard_change("examples/counts.rb", source)
    assert_flagged result, %r{examples/counts\.rb:\d+}
    assert_match(/requires \{ \|count, amount\| count >= 0 && amount >= 0 \}/, result[:output])
    refute_match(/@ident|method_add_block/, result[:output])
  end

  private

  def assert_deactivated(source)
    assert_flagged guard_change("examples/counts.rb", source), /requires|contract|train/
  end

  def assert_flagged(result, pattern)
    refute result[:status], result[:output]
    assert_match(pattern, result[:output])
    assert_match(/oracle-guard-override/, result[:output])
  end

  def with_base_override(path, contents)
    with_repo do |dir|
      write(dir, path, contents)
      commit(dir, "update base #{path}")
      git(dir, "branch", "-f", "main", "HEAD")
      yield dir
    end
  end

  def with_block_contract_repo
    with_repo do |dir|
      write(dir, "test/runtime_test.rb", <<~RUBY)
        class RuntimeTest
          def test_super_and_original_receiver
            parent = Class.new { def calculate(x) = x }
            child = Class.new(parent) do
              extend Trustmark
              contract do
                ensures { |x, result| result == x + 1 }
              end
              def calculate(x)
                super + 1
              end
            end
          end

          def test_class_method_contract_does_not_attach_to_the_next_instance_method
            klass = Class.new { extend Trustmark }
            klass.class_eval do
              contract do
                ensures { |result| result == 1 }
              end
              def self.bad = 0
              def normal = 2
            end
          end
        end
      RUBY
      commit(dir, "add block-bodied contracts")
      git(dir, "branch", "-f", "main", "HEAD")
      yield dir
    end
  end

  def anonymous_repo
    with_repo do |dir|
      write(dir, "test/runtime_test.rb", <<~RUBY)
        class RuntimeTest
          def test_one
            klass = Class.new do
              extend Trustmark
              contract do
                requires { |value| value > 0 }
              end
              def call(value) = value
            end
          end
        end
      RUBY
      commit(dir, "add anonymous contract")
      git(dir, "branch", "-f", "main", "HEAD")
      yield dir
    end
  end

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
    event = File.join(dir, "event.json")
    sha = git(dir, "rev-parse", "HEAD").strip
    File.write(event, JSON.generate("pull_request" => {
      "labels" => Array(@labels).map { |name| { "name" => name } },
      "head" => { "sha" => sha }
    }))
    env["GITHUB_EVENT_PATH"] = event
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
