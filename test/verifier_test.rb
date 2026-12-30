require "minitest/autorun"
require_relative "tracepoint_helper"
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

  def test_unsupported_operators_and_calls_rejected
    assert_equal :unsupported, check(body: "x ** 2").status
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

  def test_sig_between_contract_and_method_is_accepted
    text = source.sub("  def add(x)", "  sig { params(x: Integer).returns(Integer) }\n  def add(x)")
    refute_equal source, text
    result = checker.source(text).first
    assert_equal :proved, result.status
    assert_equal "MathExample#add", result.name
  end

  def test_sig_types_are_not_solver_assumptions
    text = source.sub("  def add(x)", "  sig { params(x: String).returns(String) }\n  def add(x)")
    result = checker.source(text).first
    assert_equal :unsupported, result.status
    integer = checker.source(source.sub("  def add(x)", "  sig { params(x: Integer).returns(Integer) }\n  def add(x)")).first
    assert_equal :proved, integer.status
  end

  def test_parenthesized_and_generic_sigs_are_unsupported
    {
      "sig { (void).params(x: Integer) }" => :unsupported,
      "sig { (abstract).params(x: Integer).returns(Integer) }" => :unsupported,
      "sig { params(x: T.nilable(Integer)).returns(T.nilable(Integer)) }" => :unsupported,
      "sig { params(x: T::Array[Integer]).returns(T::Array[Integer]) }" => :unsupported
    }.each do |sig, status|
      text = source.sub("  def add(x)", "  #{sig}\n  def add(x)")
      result = checker.source(text).first
      assert_equal status, result.status, sig
    end
  end

  def test_void_sig_is_not_proved
    text = source.sub("  def add(x)", "  sig { params(x: Integer).void }\n  def add(x)")
    refute_equal source, text
    result = checker.source(text).first
    assert_equal :unsupported, result.status
    assert_match(/void|abstract|runtime return|plain params|sig layout/, result.detail)
  end

  def test_sig_association_across_positions_and_kinds
    positions = {
      above_contract: "  %<sig>s\n  contract do\n",
      between_contract_and_def: nil,
      private_gap: "  %<sig>s\n  private\n  contract do\n",
      protected_gap: "  %<sig>s\n  protected\n  contract do\n",
      public_gap: "  %<sig>s\n  public\n  contract do\n",
      blank_and_comment: "  %<sig>s\n\n  # separated\n  contract do\n"
    }
    kinds = {
      void: "sig { params(x: Integer).void }",
      abstract: "sig { abstract.params(x: Integer).returns(Integer) }",
      overridable: "sig { overridable.params(x: Integer).returns(Integer) }",
      plain: "sig { params(x: Integer).returns(Integer) }"
    }

    positions.each do |position, template|
      kinds.each do |kind, sig|
        text = if position == :between_contract_and_def
          source.sub("  def add(x)", "  #{sig}\n  private\n  def add(x)")
        else
          source.sub("  contract do\n", format(template, sig: sig))
        end
        refute_equal source, text, "#{position} #{kind}"
        result = checker.source(text).first
        if kind == :plain
          assert_equal :proved, result.status, "#{position} #{kind}: #{result.detail}"
        else
          assert_equal :unsupported, result.status, "#{position} #{kind}: #{result.detail}"
        end
      end
    end
  end

  def test_uncertain_sig_layouts_are_unsupported
    contract = <<~RUBY
      contract do
        inputs x: Integer
        returns Integer
        ensures { |x, result| result == x + 1 }
        pure
      end
      def add(x)
        x + 1
      end
    RUBY
    sources = [
      "sig { params(x: Integer).void }\nFOO = 1\n#{contract}",
      "if true\n  sig { params(x: Integer).void }\nend\n#{contract}",
      "self.sig { params(x: Integer).void }\n#{contract}"
    ]
    sources.each do |body|
      text = "class MathExample\n  extend Trustmark\n  #{body}end\n"
      result = checker.source(text).first
      assert_equal :unsupported, result.status, body
    end
  end

  def test_void_sig_above_the_contract_is_not_proved
    text = source.sub("  contract do", "  sig { params(x: Integer).void }\n  contract do")
    refute_equal source, text
    result = checker.source(text).first
    assert_equal :unsupported, result.status
  end

  def test_abstract_sig_above_the_contract_is_not_proved
    text = source.sub("  contract do", "  sig { abstract.params(x: Integer).returns(Integer) }\n  contract do")
    refute_equal source, text
    result = checker.source(text).first
    assert_equal :unsupported, result.status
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
