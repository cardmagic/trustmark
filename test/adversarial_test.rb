# frozen_string_literal: true
require_relative "tracepoint_helper"
require "minitest/autorun"
require "trustmark/verifier"
require "trustmark"
require "tmpdir"
require "fileutils"
require "open3"

class AdversarialTest < Minitest::Test
  def fixture(body: "x + 1", pre: "x >= 0", post: "result > x")
    <<~RUBY_SOURCE
      class Example
        extend Trustmark
        contract do
          inputs x: Integer
          returns Integer
          requires { |x| #{pre} }
          ensures { |x, result| #{post} }
          pure
        end
        def increment(x)
          #{body}
        end
      end
    RUBY_SOURCE
  end

  def check(source)
    Trustmark::Verifier::Check.new.source(source).map(&:status)
  end

  def test_unsupported_ruby_cannot_be_mislabeled_proved
    expressions = ["x.divmod(2)", "x.fdiv(2)", "x.remainder(2)", "x.clamp(0..10)", "x ** 2", "x.to_f", "x + 1.0", "x & 1",
      "x&.+(1)", "x + *[1]", "x + 1 if x > 0", "return x + 1", "x += 1",
      "begin; x + 1; rescue; x; end", "x + 1; ensure; x", "@x + 1", "x + other()",
      "Integer(x)", "(1..x).sum", "yield x", "x ? 1 : 2", "nil", "1r", "1i"]
    expressions.each do |expression|
      assert_equal [:unsupported], check(fixture(body: expression)), expression
    end
    ["result", "result == 1.0", "result > x && x", "result.is_a?(Integer)", "result >= @x"].each do |predicate|
      assert_equal [:unsupported], check(fixture(post: predicate)), predicate
    end
  end

  def test_reopened_class_cannot_hide_a_redefinition
    original = fixture
    assert_equal [:unsupported], check(original + "\nclass Example; def increment(x) = x - 1; end")
    assert_equal [:unsupported], check(original + "\nif true; class Example; def increment(x) = x - 1; end; end")
    nested = "module Outer\n#{original}\nend"
    assert_equal [:unsupported], check(nested + "\nclass Outer::Example; def increment(x) = x - 1; end")
    assert_equal [:proved], check(original + "\nclass Other; def increment(x) = x - 1; end")
  end

  def test_literal_method_changes_cannot_hide_the_proved_body
    changes = ["alias increment other", "undef increment", "alias_method :increment, :other", "define_method(:increment) { |x| x - 1 }", "remove_method(:increment)", "attr_reader :increment"]
    changes.each do |change|
      assert_equal [:unsupported], check(fixture + "\nclass Example; #{change}; end"), change
    end
  end

  def test_obvious_dispatch_assumption_violations_are_not_proved
    ["Integer = Float", "::Integer = Float", "::Integer, Other = Float, 0", "class << Integer; end", "class Integer; def +(x) = self; end", "module Trustmark; end", "using UntrustedRefinement", "class Example; def self.contract; end; end"].each do |prefix|
      assert_equal [:unsupported], check(prefix + "\n" + fixture), prefix
    end
  end

  def test_declaration_and_parameter_shapes_fail_closed
    variants = [
      fixture.sub("inputs x: Integer", "inputs y: Integer"),
      fixture.sub("inputs x: Integer", "inputs x: Float"),
      fixture.sub("returns Integer", "returns Numeric"),
      fixture.sub("def increment(x)", "def increment(x=other())"),
      fixture.sub("def increment(x)", "def increment(*x)"),
      fixture.sub("def increment(x)", "def other.increment(x)"),
      fixture.sub("|x, result|", "|x, result, extra|"),
      fixture.sub("|x, result|", "|x, result = 0|"),
      fixture.sub("pure\n", "pure(true)\n"),
      fixture.sub("ensures { |x, result| result > x }", "ensures { |x, result| true }; requires { |x| x == 0 && x == 1 }")
    ]
    variants[0...-1].each { |source| assert_equal [:unsupported], check(source), source }
    assert_equal [:vacuous], check(variants.last)
  end

  def test_integer_precision_and_mutations
    huge = 2**200
    assert_equal [:proved], check(fixture(body: "x + 1", pre: "x == #{huge}"))
    assert_equal [:counterexample], check(fixture(body: "x", pre: "x == #{huge}"))
    assert_equal [:proved], check(fixture(body: "x * x", pre: "true", post: "result >= 0"))
    assert_equal [:counterexample], check(fixture(body: "-(x * x)", pre: "true", post: "result >= 0"))
  end

  def test_exhaustive_small_domain_agrees_with_executed_ruby
    # Every input in this deliberately finite precondition is enumerated.
    # These are test-owned expressions, not user-controlled source.
    bodies = ["x + 1", "x - 1", "x * x", "-x", "if x < 0; -x; else; x; end", "if x == 0 || x == 1; 2; else; x; end"]
    posts = ["result >= 0", "result > x", "result != x", "result <= 9 && result >= -9"]
    bodies.product(posts).each do |body, post|
      reference = eval("->(x) { #{body} }")
      predicate = eval("->(x, result) { #{post} }")
      expected = (-3..3).all? { |x| predicate.call(x, reference.call(x)) } ? :proved : :counterexample
      source = fixture(body: body, pre: "x >= -3 && x <= 3", post: post)
      assert_equal [expected], check(source), "#{body}; #{post}"
      Object.send(:remove_const, :Example) if Object.const_defined?(:Example)
      path = File.join(Dir.mktmpdir("trustmark"), "trustmark_adversarial_#{body.hash}_#{post.hash}.rb")
      File.write(path, source)
      load path
      FileUtils.remove_entry(File.dirname(path))
      instance = Example.new
      (-3..3).each do |x|
        result = reference.call(x)
        if predicate.call(x, result)
          assert_equal result, instance.increment(x)
        else
          assert_raises(Trustmark::PostconditionError) { instance.increment(x) }
        end
      end
    end
  end

  def test_real_solver_errors_and_deadline_do_not_prove
    scripts = ["printf 'sat\\nunsat\\n'", "printf 'sat\\n'; exit 1", "printf 'sat\\n'; printf 'error\\n' >&2", "printf 'unknown\\n'", "exec sleep 60"]
    Dir.mktmpdir("trustmark-solver-test") do |dir|
      executable = File.join(dir, "solver")
      scripts.each do |script|
        File.write(executable, "#!/bin/sh\n#{script}\n")
        File.chmod(0o700, executable)
        start = Process.clock_gettime(Process::CLOCK_MONOTONIC)
        result = Trustmark::Verifier::Check.new(z3: executable, timeout_ms: 50).source(fixture).first
        assert_equal :unknown, result.status, script
        assert_operator Process.clock_gettime(Process::CLOCK_MONOTONIC) - start, :<, 5
      end
    end
  end

  def test_expected_proof_inventory_prevents_accidental_removal
    args = [RbConfig.ruby, "-Ilib", "exe/trustmark", "verify", "--expect", "TrainingCounts#train", "--expect", "TrainingCounts#untrain"]
    output, status = Open3.capture2e(*args, "examples/counts.rb")
    assert status.success?, output
    Dir.mktmpdir do |dir|
      path = File.join(dir, "reduced.rb")
      File.write(path, File.read("examples/counts.rb").split("  contract do").take(2).join("  contract do") + "end\n")
      output, status = Open3.capture2e(*args, path)
      refute status.success?
      assert_match(/inventory mismatch/, output)
      assert_match(/TrainingCounts#untrain/, output)
    end
  end
end
