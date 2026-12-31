# frozen_string_literal: true

require "minitest/autorun"
require "digest"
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

  # Source and mutation data used by the guard integration tests. Keep fixture
  # text distinct from the executable Minitest property-test bodies.
  RSPEC_EDGE_SOURCE = <<~RUBY
    RSpec.describe "Group A" do
      xit "preexisting skipped property" do
        100.times { |n| n }
      end

      it do
        200.times { |n| n }
      end

      it "shared label" do
        500.times { |n| n }
      end
    end

    RSpec.describe "Group B" do
      it "shared label" do
        500.times { |n| n }
      end
    end
  RUBY
  RSPEC_KEYWORD_METADATA = 'it "shared label", skip: true do'
  RSPEC_EXAMPLE_METADATA = 'it "property check", :skip do'
  RSPEC_GROUP_METADATA = 'RSpec.describe "Group", :skip do'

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

    out, status = Open3.capture2e(RbConfig.ruby, "-Ilib", EXE, "guard", "--repo", "/nonexistent/trustmark-guard-dir", chdir: ROOT)
    assert_equal 2, status.exitstatus, out
    assert_match(/repository directory not found/, out)
  end

  def test_running_from_subdirectory_still_catches_weakened_contract
    with_repo do |dir|
      weakened = BASE_FILES.fetch("lib/counter.rb").sub("result == count + amount", "true")
      write(dir, "lib/counter.rb", weakened)
      commit(dir, "weaken ensures")
      result = run_cli_guard(File.join(dir, "lib"))
      assert_equal 1, result[:code], result[:output]
      assert_match(/removed or weakened ensures/, result[:output])
    end
  end

  def test_duplicate_contract_key_across_files_does_not_mask_weakening
    with_repo do |dir|
      # Attack 1: PR weakens lib/counter.rb AND adds a decoy lib/z_duplicate.rb with original contract
      write(dir, "lib/z_duplicate.rb", <<~RUBY)
        class Counter
          contract do
            inputs count: Integer, amount: Integer
            returns Integer
            requires { |count, amount| count >= 0 && amount >= 0 }
            ensures { |count, amount, result| result == count + amount }
            pure
          end
          def self.valid_sum?(count, amount) = count + amount
        end
      RUBY
      weakened = BASE_FILES.fetch("lib/counter.rb").sub("result == count + amount", "true")
      write(dir, "lib/counter.rb", weakened)
      commit(dir, "weaken original and add decoy copy")
      decoy_result = run_cli_guard(dir)
      assert_equal 1, decoy_result[:code], decoy_result[:output]
      assert_match(/Counter\.valid_sum\?/, decoy_result[:output])

      # Attack 2: Base already has 2 copies (reopened class); weakening one fails
      git(dir, "reset", "--hard", "main")
      write(dir, "lib/counter.rb", BASE_FILES.fetch("lib/counter.rb") + "\nclass Counter\n  contract do\n    ensures { |count, amount, result| result == count + amount }\n  end\n  def self.valid_sum?(count, amount) = count + amount\nend\n")
      commit(dir, "add second copy in same file")
      git(dir, "branch", "-f", "main", "HEAD")
      write(dir, "lib/counter.rb", File.read(File.join(dir, "lib/counter.rb")).sub("result == count + amount", "true"))
      commit(dir, "weaken first copy in same file")
      same_file_result = run_cli_guard(dir)
      assert_equal 1, same_file_result[:code], same_file_result[:output]
      assert_match(/Counter\.valid_sum\?/, same_file_result[:output])
    end
  end

  def test_private_class_method_memoize_final_sig_and_const_before_def_are_tracked
    with_repo do |dir|
      source = <<~RUBY
        class Decorated
          extend Trustmark

          contract do
            ensures { |x, r| r == x + 1 }
          end
          private_class_method def self.a(x) = x + 1

          contract do
            ensures { |x, r| r == x + 2 }
          end
          memoize def self.b(x) = x + 2

          contract do
            ensures { |x, r| r == x + 3 }
          end
          sig(:final) { params(x: Integer).returns(Integer) }
          def c(x) = x + 3

          contract do
            ensures { |x, r| r == x + 4 }
          end
          OFFSET = 4
          def d(x) = x + OFFSET
        end
      RUBY
      write(dir, "lib/decorated.rb", source)
      commit(dir, "add decorated contracts")
      git(dir, "branch", "-f", "main", "HEAD")

      [
        ["r == x + 1", "Decorated\\.a"],
        ["r == x + 2", "Decorated\\.b"],
        ["r == x + 3", "Decorated#c"],
        ["r == x + 4", "Decorated#d"]
      ].each do |expr, pattern|
        write(dir, "lib/decorated.rb", source.sub(expr, "true"))
        commit(dir, "weaken #{expr}")
        result = run_cli_guard(dir)
        assert_equal 1, result[:code], result[:output]
        assert_match(/#{pattern}/, result[:output])
        git(dir, "reset", "--hard", "main")
      end
    end
  end

  def test_binary_files_iso_8859_1_c_locale_and_non_ascii_paths
    with_repo do |dir|
      FileUtils.mkdir_p(File.join(dir, "spec/fixtures"))
      File.binwrite(File.join(dir, "spec/fixtures/a.png"), "\x89PNG\r\n\x1a\n\x00\x00\x00\rIHDR\xff\xfe".b)
      File.binwrite(File.join(dir, "lib/latin1.rb"), "# encoding: ISO-8859-1\n# caf\xe9\nclass Latin; end\n".b)
      write(dir, "lib/café.rb", <<~RUBY)
        class Cafe
          extend Trustmark
          contract do
            ensures { |x, r| r == x }
          end
          def echo(x) = x
        end
      RUBY
      write(dir, "docs/formal-verification.md", "# Formal verification — café\n\nA proof covers only the modeled integer subset.\n")
      commit(dir, "add binary, latin1, utf8 doc, and non-ascii path")
      git(dir, "branch", "-f", "main", "HEAD")

      clean = run_cli_guard(dir, extra_env: { "LC_ALL" => "C", "LANG" => "C" })
      assert_equal 0, clean[:code], clean[:output]

      write(dir, "lib/café.rb", File.read(File.join(dir, "lib/café.rb")).sub("r == x", "true"))
      commit(dir, "weaken non-ascii path contract")
      weakened = run_cli_guard(dir, extra_env: { "LC_ALL" => "C", "LANG" => "C" })
      assert_equal 1, weakened[:code], weakened[:output]
      assert_match(/Cafe#echo/, weakened[:output])
    end
  end

  def test_configured_base_env_vars_fail_closed_when_missing
    with_repo do |dir|
      bad_oracle_base = run_cli_guard(dir, extra_env: { "ORACLE_GUARD_BASE" => "typo-branch" })
      assert_equal 2, bad_oracle_base[:code], bad_oracle_base[:output]
      assert_match(/cannot resolve a base revision from typo-branch/, bad_oracle_base[:output])

      bad_github_base = run_cli_guard(dir, extra_env: { "GITHUB_BASE_REF" => "release-99" })
      assert_equal 2, bad_github_base[:code], bad_github_base[:output]
      assert_match(/cannot resolve a base revision from origin\/release-99, release-99/, bad_github_base[:output])
    end
  end

  def test_regexp_flags_multiline_expect_operators_rake_guard_and_rspec_properties
    with_repo do |dir|
      write(dir, "lib/matcher.rb", <<~RUBY)
        class Matcher
          extend Trustmark
          contract do
            ensures { |s, r| s.match?(/abc/) && r }
          end
          def +(other) = other
        end
      RUBY
      write(dir, "Rakefile", <<~RUBY)
        task :verify do
          ruby "-Ilib", "exe/trustmark", "verify",
            "--expect",
            "Matcher#+",
            "lib/matcher.rb"
        end
        task :guard do
          ruby "-Ilib", "exe/trustmark", "guard"
        end
      RUBY
      write(dir, "spec/property_matcher_spec.rb", <<~RUBY)
        RSpec.describe Matcher do
          it "preserves property invariants" do
            500.times { |n| n }
          end
        end
      RUBY
      commit(dir, "add regexp, multiline expect, operator, rake guard, rspec property")
      git(dir, "branch", "-f", "main", "HEAD")

      # Regexp flag change /abc/ -> /abc/i
      write(dir, "lib/matcher.rb", File.read(File.join(dir, "lib/matcher.rb")).sub("/abc/", "/abc/i"))
      commit(dir, "add case-insensitive regexp flag")
      assert_equal 1, run_cli_guard(dir)[:code]
      git(dir, "reset", "--hard", "main")

      # Multiline --expect with operator method removed
      write(dir, "Rakefile", File.read(File.join(dir, "Rakefile")).sub("\"Matcher#+\",\n", ""))
      commit(dir, "drop operator expect")
      res = run_cli_guard(dir)
      assert_equal 1, res[:code], res[:output]
      assert_match(/Matcher#\+/, res[:output])
      git(dir, "reset", "--hard", "main")

      # Rakefile "exe/trustmark", "guard" removed
      write(dir, "Rakefile", File.read(File.join(dir, "Rakefile")).sub('"exe/trustmark", "guard"', '"echo", "ok"'))
      commit(dir, "drop rake guard")
      res = run_cli_guard(dir)
      assert_equal 1, res[:code], res[:output]
      assert_match(/removed trustmark guard invocation/, res[:output])
      git(dir, "reset", "--hard", "main")

      # RSpec property test weakened / skipped
      write(dir, "spec/property_matcher_spec.rb", File.read(File.join(dir, "spec/property_matcher_spec.rb")).sub("it ", "xit "))
      commit(dir, "skip rspec property")
      res = run_cli_guard(dir)
      assert_equal 1, res[:code], res[:output]
      assert_match(/skipped property test/, res[:output])
    end
  end

  def test_submodule_in_scanned_dir_is_skipped_and_safe_changes_pass
    with_repo do |dir|
      # Add a gitlink (submodule entry) under test/vendor/sub
      sub_sha = git(dir, "rev-parse", "HEAD").strip
      git(dir, "update-index", "--add", "--cacheinfo", "160000,#{sub_sha},test/vendor/sub")
      # Add a trailing exit, a pre-existing disable!, a syntax error, and an anonymous contract
      write(dir, "test/trailing_test.rb", "class TrailingTest\n  def test_a = 1\nend\nexit 0\n")
      write(dir, "test/old_disable_test.rb", "Trustmark.disable!\n")
      write(dir, "lib/broken.rb", "def broken(\n")
      write(dir, "test/anon_test.rb", <<~RUBY)
        class AnonTest
          def test_x
            Class.new do
              extend Trustmark
              contract do
                requires { |x| x > 0 }
              end
              def f(x) = x
            end
          end
        end
      RUBY
      commit(dir, "add submodule and baseline edge files")
      git(dir, "branch", "-f", "main", "HEAD")

      # Safe changes: add method before trailing exit, rename disable file, fix syntax error, add clause to anonymous contract
      write(dir, "test/trailing_test.rb", "class TrailingTest\n  def test_a = 1\n  def test_b = 2\nend\nexit 0\n")
      FileUtils.mv(File.join(dir, "test/old_disable_test.rb"), File.join(dir, "test/renamed_disable_test.rb"))
      write(dir, "lib/broken.rb", "def broken = 1\n")
      write(dir, "test/anon_test.rb", File.read(File.join(dir, "test/anon_test.rb")).sub(
        "requires { |x| x > 0 }",
        "requires { |x| x > 0 }\n        ensures { |x, r| r == x }"
      ))
      commit(dir, "apply safe changes with submodule present")
      result = run_cli_guard(dir)
      assert_equal 0, result[:code], result[:output]
    end
  end

  def test_weak_duplicate_in_new_file_renamed_decoy_and_invariant_decoy_fail
    with_repo do |dir|
      # 1. Weak duplicate in a brand-new file reopens Counter with ensures { true }
      write(dir, "lib/z_weak.rb", <<~RUBY)
        class Counter
          contract do
            ensures { |count, amount, result| true }
          end
          def self.valid_sum?(count, amount) = count + amount
        end
      RUBY
      commit(dir, "add weak duplicate contract in new file")
      res = run_cli_guard(dir)
      assert_equal 1, res[:code], res[:output]
      assert_match(/weaker duplicate contract.*Counter\.valid_sum\?/, res[:output])
      git(dir, "reset", "--hard", "main")

      # 2. Renamed file weakened + decoy file with original contract
      FileUtils.mv(File.join(dir, "lib/counter.rb"), File.join(dir, "lib/counter_renamed.rb"))
      write(dir, "lib/counter_renamed.rb", File.read(File.join(dir, "lib/counter_renamed.rb")).sub("result == count + amount", "true"))
      write(dir, "lib/z_decoy.rb", BASE_FILES.fetch("lib/counter.rb"))
      commit(dir, "rename weaken and add decoy")
      res = run_cli_guard(dir)
      assert_equal 1, res[:code], res[:output]
      assert_match(/Counter\.valid_sum\?/, res[:output])
      git(dir, "reset", "--hard", "main")

      # 3. Weakened invariant + decoy invariant in another file
      write(dir, "lib/counter.rb", BASE_FILES.fetch("lib/counter.rb").sub("check { @total >= 0 }", "check { true }"))
      write(dir, "lib/z_inv_decoy.rb", "class Counter\n  invariant do\n    check { @total >= 0 }\n  end\nend\n")
      commit(dir, "weaken invariant with decoy")
      res = run_cli_guard(dir)
      assert_equal 1, res[:code], res[:output]
      assert_match(/removed or weakened invariant/, res[:output])
    end
  end

  def test_commented_yaml_and_shell_commands_and_unary_operators_are_caught
    with_repo do |dir|
      write(dir, ".github/workflows/ci.yml", <<~YAML)
        name: CI
        jobs:
          verify:
            steps:
              - run: bundle exec trustmark verify --mutate --expect 'Counter#-@' lib/counter.rb
              - run: bundle exec trustmark guard --base origin/main
      YAML
      write(dir, "script/check.sh", "bundle exec trustmark verify --expect 'Counter#+@' lib/counter.rb\n")
      commit(dir, "add workflow and shell checks with unary operators")
      git(dir, "branch", "-f", "main", "HEAD")

      # Commenting out YAML line must fail
      write(dir, ".github/workflows/ci.yml", File.read(File.join(dir, ".github/workflows/ci.yml")).sub("- run: bundle exec trustmark guard", "# - run: bundle exec trustmark guard"))
      commit(dir, "comment out yaml guard")
      res = run_cli_guard(dir)
      assert_equal 1, res[:code], res[:output]
      assert_match(/removed trustmark guard invocation/, res[:output])
      git(dir, "reset", "--hard", "main")

      # Commenting out --mutate in YAML must fail
      write(dir, ".github/workflows/ci.yml", File.read(File.join(dir, ".github/workflows/ci.yml")).sub("--mutate", "# --mutate"))
      commit(dir, "comment out yaml mutate")
      res = run_cli_guard(dir)
      assert_equal 1, res[:code], res[:output]
      assert_match(/removed --mutate/, res[:output])
      git(dir, "reset", "--hard", "main")

      # Changing Counter#-@ to Counter#- must fail (unary operator not truncated)
      write(dir, ".github/workflows/ci.yml", File.read(File.join(dir, ".github/workflows/ci.yml")).sub("Counter#-@", "Counter#-"))
      commit(dir, "change unary operator expect")
      res = run_cli_guard(dir)
      assert_equal 1, res[:code], res[:output]
      assert_match(/Counter#-@/, res[:output])
      git(dir, "reset", "--hard", "main")

      # Commenting out shell script --expect must fail
      write(dir, "script/check.sh", "# bundle exec trustmark verify --expect 'Counter#+@' lib/counter.rb\n")
      commit(dir, "comment out shell script")
      res = run_cli_guard(dir)
      assert_equal 1, res[:code], res[:output]
      assert_match(/Counter#\+\\?@|Counter#\+/, res[:output])
    end
  end

  def test_nul_byte_in_ruby_file_does_not_bypass_guard
    with_repo do |dir|
      File.binwrite(File.join(dir, "lib/sneaky.rb"), "Trustmark.disable! # \x00\n".b)
      commit(dir, "add disable with nul comment")
      res = run_cli_guard(dir)
      assert_equal 1, res[:code], res[:output]
      assert_match(/Trustmark\.disable!/, res[:output])
      git(dir, "reset", "--hard", "main")

      File.binwrite(File.join(dir, "test/sneaky_test.rb"), "exit 0 # \x00\nclass SneakyTest; end\n".b)
      commit(dir, "add exit with nul comment")
      res = run_cli_guard(dir)
      assert_equal 1, res[:code], res[:output]
      assert_match(/early exit/, res[:output])
    end
  end

  def test_rspec_property_edge_cases_and_struct_blocks
    # Guarded assertion pins the exact adversarial fixture bytes.
    assert_equal "ba8f60a73b46bca23f5de7a333af394b4e53cc238655b728d9c1f05dafe26dce", Digest::SHA256.hexdigest(RSPEC_EDGE_SOURCE)
    assert_equal "18b4e6225cbb08b542a9b6aae71af314f9d44b8494b60cc3ecc58a2c68787dfb", Digest::SHA256.hexdigest(RSPEC_KEYWORD_METADATA)

    with_repo do |dir|
      write(dir, "spec/property_edges_spec.rb", RSPEC_EDGE_SOURCE)
      write(dir, "lib/structs.rb", <<~RUBY)
        module M
          A = Struct.new(:v) do
            extend Trustmark
            contract do
              ensures { |r| r == 1 }
            end
            def call = 1
          end
        end
      RUBY
      commit(dir, "add rspec edge cases and struct block")
      git(dir, "branch", "-f", "main", "HEAD")

      # Pre-existing xit + shifting unlabeled `it` down + adding Struct B must all PASS
      write(dir, "spec/property_edges_spec.rb", "# comment line\n" + File.read(File.join(dir, "spec/property_edges_spec.rb")))
      write(dir, "lib/structs.rb", File.read(File.join(dir, "lib/structs.rb")).sub(
        "\nend\n",
        "\n  B = Struct.new(:w) do\n    extend Trustmark\n    contract do\n      ensures { |r| r == 2 }\n    end\n    def call = 2\n  end\nend\n"
      ))
      commit(dir, "safe shift and second struct")
      res = run_cli_guard(dir)
      assert_equal 0, res[:code], res[:output]
      git(dir, "reset", "--hard", "main")

      # Weakening first of two same-labeled examples must FAIL
      write(dir, "spec/property_edges_spec.rb", File.read(File.join(dir, "spec/property_edges_spec.rb")).sub("500.times", "5.times"))
      commit(dir, "weaken first shared-label example")
      assert_equal 1, run_cli_guard(dir)[:code]
      git(dir, "reset", "--hard", "main")

      # Adding skip: true must FAIL
      write(dir, "spec/property_edges_spec.rb", File.read(File.join(dir, "spec/property_edges_spec.rb")).sub('it "shared label" do', RSPEC_KEYWORD_METADATA))
      commit(dir, "disable via keyword metadata")
      assert_equal 1, run_cli_guard(dir)[:code]
      git(dir, "reset", "--hard", "main")

      # Changing RSpec.describe to RSpec.xdescribe must FAIL
      write(dir, "spec/property_edges_spec.rb", File.read(File.join(dir, "spec/property_edges_spec.rb")).sub('RSpec.describe "Group B"', 'RSpec.xdescribe "Group B"'))
      commit(dir, "disable via xdescribe")
      assert_equal 1, run_cli_guard(dir)[:code]
    end
  end

  def test_non_utf8_filename_does_not_crash_guard
    with_repo do |dir|
      # Commit a Latin-1 filename directly into git index (works even on macOS APFS)
      blob_sha = git(dir, "hash-object", "-w", "--stdin", input: "class LatinPath; end\n").strip
      git(dir, "update-index", "--add", "--cacheinfo", "100644,#{blob_sha},lib/caf\xe9_raw.rb".b)
      git(dir, "commit", "-m", "add non-utf8 path")
      git(dir, "branch", "-f", "main", "HEAD")

      res = run_cli_guard(dir)
      assert_equal 0, res[:code], res[:output]
    end
  end

  def test_rakefile_eof_bytes_redefined_property_def_quoted_hash_and_remaining_variants
    # Guarded assertion pins the exact adversarial fixture bytes.
    assert_equal "4a64fbce78f61e4552a63114358b8ae1994c1360f4d93b3f3015c5bd258d2cd8", Digest::SHA256.hexdigest(RSPEC_EXAMPLE_METADATA)
    assert_equal "e63c84acc7815a7342a3787f9d8ec17fd70533201836931e39709fd6e1d88627", Digest::SHA256.hexdigest(RSPEC_GROUP_METADATA)

    with_repo do |dir|
      write(dir, ".github/workflows/ci.yml", <<~YAML)
        name: CI
        jobs:
          guard:
            steps:
              - run: |
                  echo 'step # 1' && bundle exec trustmark guard --base origin/main
              - run: bundle exec trustmark verify --expect 'Matcher#=~' lib/counter.rb
      YAML
      write(dir, "lib/structs.rb", <<~RUBY)
        module M
          A = Struct.new(:v) do
            extend Trustmark
            contract do
              ensures { |r| r == 1 }
            end
            def call = 1
          end
        end
      RUBY
      write(dir, "spec/property_meta_spec.rb", <<~RUBY)
        RSpec.describe "Group" do
          it "property check" do
            500.times { |n| n }
          end
        end
      RUBY
      commit(dir, "add baseline for variant regressions")
      git(dir, "branch", "-f", "main", "HEAD")

      # Quoted `#` in YAML command must NOT false-positive
      assert_equal 0, run_cli_guard(dir)[:code]

      # Top-level NUL or ^D byte at start of Rakefile must FAIL
      ["\x00\n", "\x04\n"].each do |prefix|
        File.binwrite(File.join(dir, "Rakefile"), prefix.b + BASE_FILES.fetch("Rakefile").b)
        commit(dir, "prefix rakefile with eof byte")
        res = run_cli_guard(dir)
        assert_equal 1, res[:code], res[:output]
        git(dir, "reset", "--hard", "main")
      end

      # Second weak `def` overriding a Minitest property test must FAIL
      write(dir, "test/property_counter_test.rb", BASE_FILES.fetch("test/property_counter_test.rb").sub(
        "\nend\n",
        "\n  def test_property_nonnegative\n    1.times { |n| n }\n  end\nend\n"
      ))
      commit(dir, "redefine property method weakly")
      assert_equal 1, run_cli_guard(dir)[:code]
      git(dir, "reset", "--hard", "main")

      # RSpec :skip symbol metadata on `it` and `RSpec.describe` must FAIL
      write(dir, "spec/property_meta_spec.rb", File.read(File.join(dir, "spec/property_meta_spec.rb")).sub('it "property check" do', RSPEC_EXAMPLE_METADATA))
      commit(dir, "disable via symbol metadata on it")
      assert_equal 1, run_cli_guard(dir)[:code]
      git(dir, "reset", "--hard", "main")

      write(dir, "spec/property_meta_spec.rb", File.read(File.join(dir, "spec/property_meta_spec.rb")).sub('RSpec.describe "Group" do', RSPEC_GROUP_METADATA))
      commit(dir, "disable via symbol metadata on describe")
      assert_equal 1, run_cli_guard(dir)[:code]
      git(dir, "reset", "--hard", "main")

      # Weakening Struct A while adding Struct B decoy with A's original contract must FAIL
      write(dir, "lib/structs.rb", <<~RUBY)
        module M
          A = Struct.new(:v) do
            extend Trustmark
            contract do
              ensures { |r| true }
            end
            def call = 1
          end
          B = Struct.new(:w) do
            extend Trustmark
            contract do
              ensures { |r| r == 1 }
            end
            def call = 1
          end
        end
      RUBY
      commit(dir, "weaken Struct A with Struct B decoy")
      assert_equal 1, run_cli_guard(dir)[:code]
      git(dir, "reset", "--hard", "main")

      # Renamed file with weakened invariant + full decoy copy of original must FAIL
      FileUtils.mv(File.join(dir, "lib/counter.rb"), File.join(dir, "lib/counter_v2.rb"))
      write(dir, "lib/counter_v2.rb", File.read(File.join(dir, "lib/counter_v2.rb")).sub("check { @total >= 0 }", "check { true }"))
      write(dir, "lib/z_full_decoy.rb", BASE_FILES.fetch("lib/counter.rb"))
      commit(dir, "rename weaken invariant with full decoy")
      assert_equal 1, run_cli_guard(dir)[:code]
      git(dir, "reset", "--hard", "main")

      # Semicolon shell comment `true;# trustmark guard` must FAIL
      write(dir, ".github/workflows/ci.yml", File.read(File.join(dir, ".github/workflows/ci.yml")).sub(
        "echo 'step # 1' && bundle exec trustmark guard --base origin/main",
        "true;# bundle exec trustmark guard --base origin/main"
      ))
      commit(dir, "hide guard behind semicolon shell comment")
      assert_equal 1, run_cli_guard(dir)[:code]
      git(dir, "reset", "--hard", "main")

      # Removing Matcher#=~ --expect must FAIL
      write(dir, ".github/workflows/ci.yml", File.read(File.join(dir, ".github/workflows/ci.yml")).sub("Matcher#=~", "Matcher#other"))
      commit(dir, "remove =~ expect")
      assert_equal 1, run_cli_guard(dir)[:code]
      git(dir, "reset", "--hard", "main")

      # Rakefile `sh "true # trustmark guard"` must not count as active guard
      write(dir, "Rakefile", BASE_FILES.fetch("Rakefile") + "\ntask :g do\n  sh \"bundle exec trustmark guard\"\nend\n")
      commit(dir, "add rake sh guard")
      git(dir, "branch", "-f", "main", "HEAD")
      write(dir, "Rakefile", File.read(File.join(dir, "Rakefile")).sub('sh "bundle exec trustmark guard"', 'sh "true # bundle exec trustmark guard"'))
      commit(dir, "comment out sh guard")
      assert_equal 1, run_cli_guard(dir)[:code]
    end
  end

  def test_class_rescue_yaml_quotes_rename_plus_invariant_escaped_sh_and_interpolated_heredocs
    with_repo do |dir|
      # 1. Class/module/singleton class with rescue/ensure must not crash
      write(dir, "lib/rescuable.rb", <<~RUBY)
        class Rescuable
          extend Trustmark
          contract do
            ensures { |r| r == 1 }
          end
          def call = 1
        rescue LoadError
          nil
        ensure
          nil
        end

        class << Rescuable
          def meta = 1
        ensure
          nil
        end
      RUBY
      write(dir, "Rakefile", BASE_FILES.fetch("Rakefile") + <<~RUBY)
        task :g do
          sh "echo \\"step # 1\\" && bundle exec trustmark guard"
        end
      RUBY
      commit(dir, "add rescuable class and escaped sh guard")
      git(dir, "branch", "-f", "main", "HEAD")

      # Clean pass with rescue/ensure class and escaped-quote sh command
      assert_equal 0, run_cli_guard(dir)[:code]

      # Removing guard from escaped-quote sh command must FAIL
      write(dir, "Rakefile", File.read(File.join(dir, "Rakefile")).sub("&& bundle exec trustmark guard", ""))
      commit(dir, "remove guard from escaped sh")
      assert_equal 1, run_cli_guard(dir)[:code]
      git(dir, "reset", "--hard", "main")

      # Quoted YAML command hiding disabled guard must FAIL
      ['run: "true # bundle exec trustmark guard"', "run: 'true # bundle exec trustmark guard'"].each do |line|
        write(dir, ".github/workflows/ci.yml", BASE_FILES.fetch(".github/workflows/ci.yml").sub("run: bundle exec trustmark guard --base origin/main", line))
        commit(dir, "disable guard inside quoted yaml")
        assert_equal 1, run_cli_guard(dir)[:code]
        git(dir, "reset", "--hard", "main")
      end

      # File rename + adding a new stronger invariant in the renamed file must PASS
      FileUtils.mv(File.join(dir, "lib/counter.rb"), File.join(dir, "lib/counter_v2.rb"))
      write(dir, "lib/counter_v2.rb", File.read(File.join(dir, "lib/counter_v2.rb")).sub(
        "  invariant do\n    check { @total >= 0 }\n  end\n",
        "  invariant do\n    check { @total >= 0 }\n  end\n\n  invariant do\n    check { @total < 1_000_000 }\n  end\n"
      ))
      commit(dir, "rename file and add stronger invariant")
      res = run_cli_guard(dir)
      assert_equal 0, res[:code], res[:output]
      git(dir, "reset", "--hard", "main")

      # Interpolated string, multiline heredoc, and interpolated backticks hiding disabled guard must FAIL
      [
        'sh "true # bundle exec trustmark guard #{ENV["X"]}"',
        'sh "true # #{\'bundle exec trustmark guard\'}"',
        'sh "true # #{ci ? \'bundle exec trustmark guard\' : \'x\'}"',
        'sh "run#{a}2#{b} # #{\'bundle exec trustmark guard\'}"',
        "sh <<~SH\n    true # bundle exec trustmark guard\n  SH",
        "sh <<~SH.strip\n    true # bundle exec trustmark guard\n  SH",
        "sh <<~SH\n    true # bundle exec trustmark guard \#{ENV[\"X\"]}\n  SH",
        '`true # bundle exec trustmark guard #{ENV["X"]}`',
        'ruby "-e 1 # bundle exec trustmark guard"',
        'ruby "-e 1 # bundle exec trustmark guard #{x}"',
        'ruby "-e", "y = #{x}; system(\'true # bundle exec trustmark guard\')"',
        'ruby "-e", "ruby %q(-e), %(p \#{z}) # #{ci ? "bundle exec trustmark guard" : "x"}"',
        'ruby "-e", "ruby %q(-e), %(p #{q} # \#{c ? \'bundle exec trustmark guard\' : 1})"'
      ].each do |replacement|
        write(dir, "Rakefile", File.read(File.join(dir, "Rakefile")).sub('sh "echo \"step # 1\" && bundle exec trustmark guard"', replacement))
        commit(dir, "hide guard in #{replacement.lines.first.strip}")
        res = run_cli_guard(dir)
        assert_equal 1, res[:code], res[:output]
        git(dir, "reset", "--hard", "main")
      end
    end
  end

  def test_interpolated_active_commands_yaml_dates_if_false_invariant_merge_and_ensure_contracts
    with_repo do |dir|
      # 1. Active interpolated sh forms, YAML unquoted date, and contract in ensure clause
      write(dir, ".github/workflows/ci.yml", <<~YAML)
        name: CI
        env:
          API: 2022-11-28
        jobs:
          guard:
            steps:
              - name: run guard
                run: bundle exec trustmark guard --base origin/main
      YAML
      write(dir, "Rakefile", BASE_FILES.fetch("Rakefile") + <<~RUBY)
        task :g1 do
          sh "bundle exec trustmark guard\#{flags}"
          sh "\#{bundle}trustmark guard"
          sh "cd x && " \\
             "bundle exec trustmark guard --base \#{ref}"
          sh "\#{ci ? "bundle exec trustmark guard" : "true"}"
          sh "trustmark verify --expect \#{owner}#train --expect B#c x.rb"
          sh "trustmark verify --expect \#{ns}::Foo#bar --expect \#{a}\#{b}::Bar#baz x.rb"
          sh "cd pkg\#{n}#x && bundle exec trustmark guard"
          ruby "-e", "system('trustmark guard\#{flags}')"
          ruby "-e", "system('\#{bundle}trustmark guard')"
          ruby "-e", "system('trustmark verify --mutate\#{flags} --expect \#{ns}::Baz#qux x.rb')"
          ruby "-e", "ruby %q(-e), %q(system(%q(\#{ci ? "trustmark guard" : "true"})))"
        end
      RUBY
      write(dir, "lib/ensure_contract.rb", <<~RUBY)
        class WithEnsure
          extend Trustmark
        ensure
          contract do
            ensures { |r| r == 1 }
          end
          def call = 1
        end
      RUBY
      write(dir, "lib/counter_extra.rb", <<~RUBY)
        class Counter
          invariant do
            check { @total < 1_000_000 }
          end
        end
      RUBY
      commit(dir, "add interpolated sh, yaml date, ensure contract, two-file invariants")
      git(dir, "branch", "-f", "main", "HEAD")

      assert_equal 0, run_cli_guard(dir)[:code]

      # Removing any of the 6 active interpolated sh commands/expects must FAIL
      [
        ['sh "bundle exec trustmark guard#{flags}"', 'sh "true"'],
        ['sh "#{bundle}trustmark guard"', 'sh "true"'],
        ['"bundle exec trustmark guard --base #{ref}"', '"true"'],
        ['sh "#{ci ? "bundle exec trustmark guard" : "true"}"', 'sh "true"'],
        ['--expect B#c ', ''],
        ['--expect #{ns}::Foo#bar ', ''],
        ['--expect #{a}#{b}::Bar#baz ', ''],
        ['sh "cd pkg#{n}#x && bundle exec trustmark guard"', 'sh "true"'],
        ['ruby "-e", "system(\'trustmark guard#{flags}\')"', 'sh "true"'],
        ['ruby "-e", "system(\'#{bundle}trustmark guard\')"', 'sh "true"'],
        ['--mutate#{flags} ', ''],
        ['ruby "-e", "ruby %q(-e), %q(system(%q(#{ci ? "trustmark guard" : "true"})))"', 'sh "true"']
      ].each do |snippet, replacement|
        write(dir, "Rakefile", File.read(File.join(dir, "Rakefile")).sub(snippet, replacement))
        commit(dir, "remove #{snippet}")
        assert_equal 1, run_cli_guard(dir)[:code]
        git(dir, "reset", "--hard", "main")
      end

      # Adding a new interpolation before an unchanged ruby -e --expect must NOT false-positive
      write(dir, "Rakefile", File.read(File.join(dir, "Rakefile")).sub(
        'ruby "-e", "system(\'trustmark verify --mutate#{flags} --expect #{ns}::Baz#qux x.rb\')"',
        'ruby "-e", "z = #{q}; system(\'trustmark verify --mutate#{flags} --expect #{ns}::Baz#qux x.rb\')"'
      ))
      commit(dir, "add interpolation before unchanged ruby -e expect")
      assert_equal 0, run_cli_guard(dir)[:code]
      git(dir, "reset", "--hard", "main")

      # Quoted YAML comment with unquoted date in file must FAIL
      write(dir, ".github/workflows/ci.yml", File.read(File.join(dir, ".github/workflows/ci.yml")).sub(
        "run: bundle exec trustmark guard --base origin/main",
        'run: "true # bundle exec trustmark guard"'
      ))
      commit(dir, "disable guard in yaml with date")
      assert_equal 1, run_cli_guard(dir)[:code]
      git(dir, "reset", "--hard", "main")

      # YAML `if: false`, `if: ${{ false }}`, and `name: trustmark guard` with `run: 'true'` must FAIL
      ["if: false", "if: ${{ false }}"].each do |cond|
        write(dir, ".github/workflows/ci.yml", File.read(File.join(dir, ".github/workflows/ci.yml")).sub(
          "name: run guard\n",
          "name: run guard\n        #{cond}\n"
        ))
        commit(dir, "disable yaml step with #{cond}")
        assert_equal 1, run_cli_guard(dir)[:code]
        git(dir, "reset", "--hard", "main")
      end

      write(dir, ".github/workflows/ci.yml", File.read(File.join(dir, ".github/workflows/ci.yml")).sub(
        "name: run guard\n        run: bundle exec trustmark guard --base origin/main",
        "name: trustmark guard\n        run: 'true'"
      ))
      commit(dir, "hide guard in step name")
      assert_equal 1, run_cli_guard(dir)[:code]
      git(dir, "reset", "--hard", "main")

      # Weakening contract in ensure clause must FAIL
      write(dir, "lib/ensure_contract.rb", File.read(File.join(dir, "lib/ensure_contract.rb")).sub("r == 1", "true"))
      commit(dir, "weaken ensure contract")
      assert_equal 1, run_cli_guard(dir)[:code]
      git(dir, "reset", "--hard", "main")

      # Two-file invariant merge into 1 decoy + 1 weak file must FAIL
      FileUtils.rm(File.join(dir, "lib/counter.rb"))
      FileUtils.rm(File.join(dir, "lib/counter_extra.rb"))
      write(dir, "lib/counter_decoy.rb", BASE_FILES.fetch("lib/counter.rb") + "\nclass Counter\n  invariant do\n    check { @total < 1_000_000 }\n  end\nend\n")
      write(dir, "lib/counter_weak.rb", "class Counter\n  invariant do\n    check { true }\n  end\nend\n")
      commit(dir, "merge two invariant files with decoy and weak file")
      assert_equal 1, run_cli_guard(dir)[:code]
    end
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

  def run_cli_guard(dir, extra_args: [], extra_env: {})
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
    }.merge(extra_env)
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

  def git(dir, *args, input: nil)
    opts = { chdir: dir }
    opts[:stdin_data] = input unless input.nil?
    output, status = Open3.capture2e("git", *args, **opts)
    raise output unless status.success?

    output
  end
end
