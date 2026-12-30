# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../lib/trustmark/verifier/mutator"

class MutatorTest < Minitest::Test
  EXE = File.expand_path("../exe/trustmark", __dir__)

  def test_counts_example_kills_all_mutants
    reports = Trustmark::Verifier::Mutator.new.file(File.expand_path("../examples/counts.rb", __dir__))
    assert_equal ["TrainingCounts#train", "TrainingCounts#untrain"], reports.map(&:name)
    reports.each do |report|
      assert_equal :killed, report.status, report.inspect
      assert_operator report.killed, :>, 0
      assert_equal report.total, report.killed
    end
  end

  def test_internal_arithmetic_kills_mutants_despite_equivalent_mutants
    reports = Trustmark::Verifier::Mutator.new.file(
      File.expand_path("../lib/trustmark/verifier/internal_arithmetic.rb", __dir__)
    )
    assert_equal 3, reports.length
    reports.each do |report|
      assert_equal :killed, report.status, report.inspect
      assert_operator report.killed, :>, 0
    end
  end

  def test_tautological_integer_postcondition_is_flagged_weak
    source = <<~RUBY
      class Tautology
        extend Trustmark

        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, result| result == result }
          pure
        end
        def double(x)
          x * 2
        end
      end
    RUBY
    reports = Trustmark::Verifier::Mutator.new.source(source)
    assert_equal 1, reports.length
    report = reports.first
    assert_equal :weak, report.status
    assert_equal 0, report.killed
    assert_operator report.survived, :>, 0
    assert_match(/0\/\d+ mutants killed by ensures/, report.detail)
  end

  def test_division_obligation_kill_does_not_mask_tautological_ensures
    source = <<~RUBY
      class WeakDivision
        extend Trustmark

        contract do
          inputs x: Integer, d: Integer
          returns Integer
          requires { |x, d| d > 0 }
          ensures { |x, d, result| true }
          pure
        end
        def quotient(x, d)
          (x + 1) / (d + 0)
        end
      end
    RUBY
    reports = Trustmark::Verifier::Mutator.new.source(source)
    assert_equal 1, reports.length
    report = reports.first
    assert_equal :weak, report.status, report.inspect
    assert_equal 0, report.killed
    assert_operator report.obligation_killed, :>, 0
  end

  def test_boolean_strong_and_tautological_contracts
    source = <<~RUBY
      class BoolChecks
        extend Trustmark

        contract do
          inputs x: Integer
          returns Trustmark::Boolean
          ensures { |x, result| result == (x > 0) }
          pure
        end
        def positive?(x)
          x > 0
        end

        contract do
          inputs x: Integer
          returns Trustmark::Boolean
          ensures { |x, result| result || !result }
          pure
        end
        def tautology?(x)
          x > 0
        end
      end
    RUBY
    reports = Trustmark::Verifier::Mutator.new.source(source)
    by_name = reports.to_h { |report| [report.name, report] }
    assert_equal :killed, by_name.fetch("BoolChecks#positive?").status
    assert_operator by_name.fetch("BoolChecks#positive?").killed, :>, 0
    assert_equal :weak, by_name.fetch("BoolChecks#tautology?").status
    assert_equal 0, by_name.fetch("BoolChecks#tautology?").killed
  end

  def test_identity_and_constant_bodies_still_generate_killable_mutants
    source = <<~RUBY
      class TrivialBodies
        extend Trustmark

        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, result| result == x }
          pure
        end
        def identity(x) = x

        contract do
          inputs flag: Trustmark::Boolean
          returns Trustmark::Boolean
          ensures { |flag, result| result == flag }
          pure
        end
        def echo(flag) = flag
      end
    RUBY
    reports = Trustmark::Verifier::Mutator.new.source(source)
    assert_equal 2, reports.length
    reports.each do |report|
      assert_equal :killed, report.status, report.inspect
      assert_operator report.killed, :>, 0
    end
  end

  def test_class_methods_defaults_let_and_helper_composition
    source = <<~RUBY
      # Multibyte UTF-8 comment: café résumé — ∑
      class ComposedMath
        extend Trustmark

        contract do
          inputs x: Integer, step: Integer
          returns Integer
          requires { |x, step| x >= 0 && step >= 1 }
          ensures { |x, step, result| result == x + step }
          pure
        end
        def self.advance(x, step: 1)
          base = x + step
          base
        end

        contract do
          inputs x: Integer
          returns Integer
          requires { |x| x >= 0 }
          ensures { |x, result| result == x + 2 }
          pure
        end
        def self.advance_twice(x)
          first = advance(x, step: 1)
          advance(first, step: 1)
        end

        contract do
          inputs x: Integer
          returns Integer
          requires { |x| x >= 0 }
          ensures { |x, result| result >= -1000 || result < -1000 }
          pure
        end
        def self.weak_caller(x)
          advance(x, step: 1)
        end
      end
    RUBY
    reports = Trustmark::Verifier::Mutator.new.source(source)
    by_name = reports.to_h { |report| [report.name, report] }
    assert_equal :killed, by_name.fetch("ComposedMath.advance").status
    assert_equal :killed, by_name.fetch("ComposedMath.advance_twice").status
    assert_equal :weak, by_name.fetch("ComposedMath.weak_caller").status
  end

  def test_unavailable_solver_fails_closed_as_unknown
    source = File.read(File.expand_path("../examples/counts.rb", __dir__))
    proved = Trustmark::Verifier::Check.new.source(source)
    broken_mutator = Trustmark::Verifier::Mutator.new(check: Trustmark::Verifier::Check.new(z3: "/nonexistent/z3"))
    reports = broken_mutator.source(source, proved)
    assert_equal 2, reports.length
    reports.each do |report|
      assert_equal :unknown, report.status
      assert_equal 0, report.killed
      assert_equal report.total, report.inconclusive
    end
  end

  def test_cli_verify_mutate_passes_and_fails_appropriately
    counts = File.expand_path("../examples/counts.rb", __dir__)
    output, status = Open3.capture2e(
      RbConfig.ruby, "-Ilib", EXE, "verify", "--mutate",
      "--expect", "TrainingCounts#train", "--expect", "TrainingCounts#untrain",
      counts, chdir: File.expand_path("..", __dir__)
    )
    assert status.success?, output
    assert_equal 2, output.scan("PROVED").length
    assert_equal 2, output.scan("MUTATED").length

    plain_output, plain_status = Open3.capture2e(
      RbConfig.ruby, "-Ilib", EXE, "verify", counts,
      chdir: File.expand_path("..", __dir__)
    )
    assert plain_status.success?, plain_output
    refute_match(/MUTATED|WEAK/, plain_output)

    Dir.mktmpdir do |dir|
      weak_path = File.join(dir, "weak.rb")
      File.write(weak_path, <<~RUBY)
        class WeakContract
          extend Trustmark

          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, result| true }
            pure
          end
          def noop(x) = x + 1
        end
      RUBY
      weak_output, weak_status = Open3.capture2e(
        RbConfig.ruby, "-Ilib", EXE, "verify", "--mutate", weak_path,
        chdir: File.expand_path("..", __dir__)
      )
      refute weak_status.success?, weak_output
      assert_match(/PROVED WeakContract#noop/, weak_output)
      assert_match(/WEAK WeakContract#noop: 0\/\d+ mutants killed by ensures/, weak_output)
    end
  end

  def test_cli_verify_mutate_handles_non_ascii_comments_under_c_locale
    Dir.mktmpdir do |dir|
      path = File.join(dir, "non_ascii_branch.rb")
      File.write(path, <<~RUBY)
        class BranchMath
          extend Trustmark

          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, result| result >= 0 && (result == x || result == -x) }
            pure
          end
          def mag(x)
            if x < 0 # café negative branch
              -x
            else
              x
            end
          end
        end
      RUBY
      output, status = Open3.capture2e(
        { "LC_ALL" => "C", "LANG" => "C" },
        RbConfig.ruby, "-Ilib", EXE, "verify", "--mutate", path,
        chdir: File.expand_path("..", __dir__)
      )
      assert status.success?, output
      assert_match(/PROVED BranchMath#mag/, output)
      assert_match(/MUTATED BranchMath#mag:/, output)
    end
  end
end
