# frozen_string_literal: true
require_relative "tracepoint_helper"
require "minitest/autorun"
require "trustmark/verifier"

class SelfVerificationTest < Minitest::Test
  SOURCE = File.expand_path("../lib/trustmark/verifier/internal_arithmetic.rb", __dir__)
  NAMES = %w[integer_magnitude adjacent_method_index solver_deadline_ms].map do |name|
    "Trustmark::Verifier::InternalArithmetic##{name}"
  end.freeze

  def test_real_implementation_proofs
    results = Trustmark::Verifier::Check.new.file(SOURCE)
    assert_equal NAMES.sort, results.map(&:name).sort
    results.each { |result| assert_equal :proved, result.status, result.detail }
  end

  def test_each_proof_rejects_a_specific_bad_implementation
    source = File.read(SOURCE)
    changes = {
      "integer_magnitude" => ["      -value\n", "      value\n"],
      "adjacent_method_index" => ["    index + 1\n", "    index + 2\n"],
      "solver_deadline_ms" => ["    timeout_ms + 1_000\n", "    timeout_ms\n"]
    }
    changes.each do |name, (before, after)|
      mutant = source.sub(before, after)
      refute_equal source, mutant
      results = Trustmark::Verifier::Check.new.source(mutant)
      assert_equal NAMES.sort, results.map(&:name).sort
      result = results.find { |proof| proof.name.end_with?("##{name}") }
      assert_equal :counterexample, result.status, result.detail
    end
  end

  def test_verifier_executes_its_own_contracted_helpers
    checker = Trustmark::Verifier::Check.new(timeout_ms: 100)
    calls = {adjacent: [], deadline: []}
    checker.define_singleton_method(:adjacent_method_index) do |index|
      calls[:adjacent] << index
      super(index)
    end
    checker.define_singleton_method(:solver_deadline_ms) do |ms|
      calls[:deadline] << ms
      super(ms)
    end
    results = checker.file(SOURCE)
    assert_equal 3, results.count { |r| r.status == :proved }
    assert_equal 3, calls[:adjacent].length
    assert_equal [100] * 6, calls[:deadline]

    expressions = Trustmark::Verifier::Expressions.new
    magnitudes = []
    expressions.define_singleton_method(:integer_magnitude) do |n|
      magnitudes << n
      super(n)
    end
    huge = 2**200
    node = Prism.parse(huge.to_s).value.statements.body.first
    term = expressions.compile(node, {})
    assert_equal huge.to_s, term.text
    assert_equal [huge], magnitudes
    assert_equal huge, expressions.send(:integer_magnitude, -huge)
  end

  def test_runtime_contracts_on_verifier_structural_operations
    expressions = Trustmark::Verifier::Expressions.new
    term = Trustmark::Verifier::Term.new(:int, "42")
    assert_same term, expressions.typed(term, :int)
    assert_raises(Trustmark::Verifier::Unsupported) { expressions.typed(term, :bool) }
    assert_raises(Trustmark::PreconditionError) { expressions.typed("42", :int) }
    checker = Trustmark::Verifier::Check.new
    assert_equal "true", checker.send(:conjunction, [])
    assert_equal "p", checker.send(:conjunction, ["p"])
    assert_equal "(and p q)", checker.send(:conjunction, ["p", "q"])
    assert_raises(Trustmark::PreconditionError) { checker.send(:conjunction, [nil]) }
    assert_raises(Trustmark::PreconditionError) { checker.send(:solver_deadline_ms, 0) }
    assert_raises(Trustmark::PreconditionError) { checker.send(:adjacent_method_index, -1) }
    assert_equal 61_000, checker.send(:solver_deadline_ms, 60_000)
    assert_equal [:parameter_names, :conjunction, :source].sort, Trustmark::Verifier::Check.trustmark_contracts.keys.sort
    assert_equal [:typed], Trustmark::Verifier::Expressions.trustmark_contracts.keys
  end

  def test_duplicate_underscore_parameters_cannot_silently_alias_proof_variables
    source = <<~RUBY_SOURCE
      class Example
        extend Trustmark
        contract do
          inputs _: Integer, _: Integer
          returns Integer
          ensures { |a, b, result| result == a }
          pure
        end
        def f(_, _)
          _
        end
      end
    RUBY_SOURCE
    result = Trustmark::Verifier::Check.new.source(source).first
    assert_equal :unsupported, result.status
    assert_match(/duplicate parameter names/, result.detail)
  end
end
