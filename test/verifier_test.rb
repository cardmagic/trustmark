require "minitest/autorun"
require "trustmark/verifier"
require "open3"

class VerifierTest < Minitest::Test
  def checker = Trustmark::Verifier::Check.new

  def source(body: "x + 1", pre: "x >= 0", post: "result > x", variant: "")
    <<~CODE
      class MathExample
        extend Trustmark
        contract do
          inputs x: Integer
          returns Integer
          requires { |x| #{pre} }
          ensures { |x, result| #{post} }
          pure
          #{variant}
        end
        def add(x)
          #{body}
        end
      end
    CODE
  end

  def check(**args)
    checker.source(source(**args)).first
  end

  def test_proof_and_counterexample
    assert_equal :proved, check.status
    result = check(body: "x - 1")
    assert_equal :counterexample, result.status
    assert_match(/a0/, result.detail)
  end

  def test_precondition_matters
    assert_equal :proved, check(body: "x", post: "result >= 0").status
    assert_equal :counterexample, check(body: "x", pre: "true", post: "result >= 0").status
  end

  def test_vacuous_contract_never_passes
    assert_equal :vacuous, check(pre: "x < 0 && x >= 0").status
  end

  def test_explicit_if_expression
    assert_equal :proved, check(body: "if x < 0; -x; else; x; end", pre: "true", post: "result >= 0").status
    assert_equal :counterexample, check(body: "if x < 0; x; else; -x; end", pre: "true", post: "result >= 0").status
  end

  def test_boolean_operators
    assert_equal :proved, check(pre: "!(x < 0) || x == 0", body: "x", post: "result >= 0 && result == x").status
  end

  def test_wrong_type_rejected
    assert_equal :unsupported, check(post: "result").status
    assert_equal :unsupported, check(body: "x >= 0").status
    assert_equal :unsupported, check(body: "1.0").status
  end

  def test_division_and_calls_rejected
    assert_equal :unsupported, check(body: "x / 2").status
    assert_equal :unsupported, check(body: "File.read('secret')").status
    assert_equal :unsupported, check(body: "@state").status
    assert_equal :unsupported, check(body: "x; x+1").status
  end

  def test_no_source_execution
    input = source.sub("class MathExample", "raise 'do not run this'\nclass MathExample")
    assert_equal :proved, checker.source(input).first.status
  end

  def test_no_fake_contract_without_extend
    result = checker.source(source.sub("extend Trustmark", "extend OtherLibrary")).first
    assert_equal :unsupported, result.status
  end

  def test_unrecognized_declaration_rejected
    assert_equal :unsupported, check(variant: "unknown_option").status
    assert_equal :unsupported, check(variant: "pure").status
  end

  def test_invalid_syntax_and_no_contract_are_not_green
    assert_equal :unsupported, checker.source("def broken(").first.status
    assert_equal :unsupported, checker.source("class Empty; end").first.status
  end

  def test_missing_solver_not_proved
    assert_equal :unknown, Trustmark::Verifier::Check.new(z3: "/nonexistent/z3").source(source).first.status
  end

  def test_duplicate_method_fails_closed
    text = source.sub(/\nend\s*\z/, "\n  def add(x) = x - 1\nend\n")
    assert_equal :unsupported, checker.source(text).first.status
  end

  def test_dynamic_contract_not_silently_ignored
    text = source + "\nif true\n contract do; end\nend"
    assert_equal [:proved, :unsupported], checker.source(text).map(&:status)
  end

  def test_counts_example_and_runtime_only_example
    assert_equal [:proved, :proved], checker.file("examples/counts.rb").map(&:status)
    assert_equal [:unsupported], checker.file("examples/best_label.rb").map(&:status)
  end

  def test_cli_exit_codes
    output, status = Open3.capture2(RbConfig.ruby, "-Ilib", "exe/trustmark", "verify", "examples/counts.rb")
    assert status.success?
    assert_equal 2, output.scan("PROVED").length
    output, status = Open3.capture2(RbConfig.ruby, "-Ilib", "exe/trustmark", "verify", "examples/best_label.rb")
    refute status.success?
    assert_match(/UNSUPPORTED/, output)
  end
end
