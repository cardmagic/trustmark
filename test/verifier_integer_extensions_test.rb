# frozen_string_literal: true

require_relative "tracepoint_helper"
require "minitest/autorun"
require "trustmark/verifier"

class VerifierIntegerExtensionsTest < Minitest::Test
  def checker = Trustmark::Verifier::Check.new

  def test_division_and_modulo_proved_for_positive_divisor_and_match_ruby_floor_semantics
    source = <<~RUBY
      class DivisionMath
        extend Trustmark

        contract do
          inputs dividend: Integer, divisor: Integer
          returns Integer
          requires { |dividend, divisor| divisor > 0 }
          ensures { |dividend, divisor, result| result == dividend / divisor }
          ensures { |dividend, divisor, result| dividend - divisor * result == dividend % divisor }
          ensures { |dividend, divisor, result| (dividend % divisor) >= 0 && (dividend % divisor) < divisor }
          pure
        end
        def floor_div(dividend, divisor)
          dividend / divisor
        end

        contract do
          inputs item_count: Integer, workers: Integer
          returns Integer
          requires { |item_count, workers| item_count >= 1 && workers >= 1 }
          ensures { |item_count, workers, result| result >= 1 && result * workers >= item_count }
          ensures { |item_count, workers, result| (result - 1) * workers < item_count }
          pure
        end
        def batch_slice_size(item_count, workers)
          (item_count + workers - 1) / workers
        end

        contract do
          inputs row_index: Integer, folds: Integer
          returns Integer
          requires { |row_index, folds| row_index >= 0 && folds >= 2 }
          ensures { |row_index, folds, result| result >= 0 && result < folds }
          pure
        end
        def fold_index(row_index, folds)
          row_index % folds
        end
      end
    RUBY

    results = checker.source(source)
    assert_equal [:proved, :proved, :proved], results.map(&:status), results.map(&:detail).join("\n")

    # Small-domain differential check verifying Ruby floor / and % match Z3's
    # SMT-LIB div/mod for negative, zero, and positive dividends with positive divisors.
    (-10..10).each do |a|
      (1..7).each do |b|
        q = a / b
        r = a % b
        assert_equal a, b * q + r
        assert r >= 0 && r < b
      end
    end

    negative_dividend_check = <<~RUBY
      class NegativeDivCheck
        extend Trustmark

        contract do
          inputs x: Integer
          returns Integer
          requires { |x| x == -7 }
          ensures { |_x, result| result == -3 }
          pure
        end
        def neg_div(x)
          x / 3
        end

        contract do
          inputs x: Integer
          returns Integer
          requires { |x| x == -7 }
          ensures { |_x, result| result == 2 }
          pure
        end
        def neg_mod(x)
          x % 3
        end
      end
    RUBY

    neg_results = checker.source(negative_dividend_check)
    assert_equal [:proved, :proved], neg_results.map(&:status), neg_results.map(&:detail).join("\n")
  end

  def test_division_and_modulo_reject_zero_or_negative_divisors_in_body_requires_and_ensures
    zero_or_neg_body = <<~RUBY
      class UnsafeDiv
        extend Trustmark

        contract do
          inputs n: Integer, d: Integer
          returns Integer
          requires { |n, d| d >= 0 }
          ensures { |_n, _d, result| result == result }
          pure
        end
        def div_zero_possible(n, d)
          n / d
        end

        contract do
          inputs n: Integer, d: Integer
          returns Integer
          requires { |n, d| d != 0 }
          ensures { |_n, _d, result| result == result }
          pure
        end
        def div_negative_possible(n, d)
          n % d
        end

        contract do
          inputs n: Integer, d: Integer
          returns Integer
          requires { |n, d| n % d == 0 && d > 0 }
          ensures { |_n, _d, result| result == 1 }
          pure
        end
        def swapped_short_circuit_requires(n, d)
          1
        end

        contract do
          inputs n: Integer, d: Integer
          returns Integer
          requires { |n, d| d >= 0 }
          ensures { |n, d, result| result == n / d }
          pure
        end
        def unsafe_ensures_div(n, d)
          0
        end
      end
    RUBY

    results = checker.source(zero_or_neg_body)
    assert_equal [:counterexample, :counterexample, :counterexample, :counterexample], results.map(&:status)
    results.each do |res|
      assert_match(/positive divisor/, res.detail)
    end
  end

  def test_short_circuit_and_branch_path_conditions_discharge_divisor_obligations
    source = <<~RUBY
      class GuardedDiv
        extend Trustmark

        contract do
          inputs n: Integer, d: Integer
          returns Integer
          requires { |n, d| d > 0 && n % d == 0 }
          ensures { |n, d, result| result * d == n }
          pure
        end
        def exact_div(n, d)
          n / d
        end

        contract do
          inputs n: Integer, d: Integer
          returns Integer
          requires { |n, d| d <= 0 || n % d == 0 }
          ensures { |n, d, result| d <= 0 ? result == 0 : result * d == n }
          pure
        end
        def guarded_or_div(n, d)
          if d <= 0
            0
          else
            n / d
          end
        end

        contract do
          inputs n: Integer, d: Integer
          returns Integer
          ensures { |n, d, result| d <= 0 || result * d <= n }
          pure
        end
        def elsif_guarded_div(n, d)
          if d < 0
            0
          elsif d == 0
            0
          else
            n / d
          end
        end
      end
    RUBY

    results = checker.source(source)
    assert_equal [:proved, :proved, :proved], results.map(&:status), results.map(&:detail).join("\n")
  end

  def test_elsif_chains_proved_counterexample_and_missing_else_rejected
    source = <<~RUBY
      class ElsifMath
        extend Trustmark

        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, result| result.between?(-1, 1) }
          ensures { |x, result| (x < 0 && result == -1) || (x == 0 && result == 0) || (x > 0 && result == 1) }
          pure
        end
        def sign(x)
          if x < 0
            -1
          elsif x == 0
            0
          else
            1
          end
        end

        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, result| result == 1 }
          pure
        end
        def bad_sign(x)
          if x < 0
            -1
          elsif x == 0
            0
          else
            1
          end
        end

        contract do
          inputs x: Integer
          returns Integer
          ensures { |_x, result| result >= 0 }
          pure
        end
        def missing_else(x)
          if x < 0
            0
          elsif x == 0
            1
          end
        end
      end
    RUBY

    results = checker.source(source)
    assert_equal [:proved, :counterexample, :unsupported], results.map(&:status)
    assert_match(/explicit else/, results.last.detail)
  end

  def test_immutable_let_bindings_and_scoped_obligations
    source = <<~RUBY
      class LetBindings
        extend Trustmark

        contract do
          inputs size: Integer, width: Integer
          returns Integer
          requires { |size, width| size >= 0 && width >= 1 }
          ensures do |size, width, result|
            expected_min = 1
            result >= expected_min && result * width >= size
          end
          pure
        end
        def row_span(size, width)
          numerator = size + width - 1
          raw = numerator / width
          if raw < 1
            1
          else
            raw
          end
        end

        contract do
          inputs x: Integer, y: Integer
          returns Integer
          requires { |x, y| x >= 0 && y >= 0 }
          ensures { |_x, _y, result| result >= 0 }
          pure
        end
        def branch_local_reuse(x, y)
          if x > y
            delta = x - y
            delta * 2
          else
            delta = y - x
            delta * 3
          end
        end

        contract do
          inputs x: Integer
          returns Integer
          ensures { |_x, result| result >= 0 }
          pure
        end
        def let_guarded_division(x)
          d = x.abs + 1
          100 / d
        end

        contract do
          inputs x: Integer
          returns Integer
          ensures { |_x, result| result >= 0 }
          pure
        end
        def let_unsafe_division(x)
          d = x - 1
          100 / d
        end

        contract do
          inputs x: Integer
          returns Integer
          requires { |x| x >= 0 }
          ensures { |x, result| result >= 0 }
          pure
        end
        def bool_let_binding(x)
          nonneg = x >= 0
          if nonneg
            x
          else
            0
          end
        end
      end
    RUBY

    results = checker.source(source)
    assert_equal [:proved, :proved, :proved, :counterexample, :proved], results.map(&:status), results.map(&:detail).join("\n")
    assert_match(/positive divisor/, results[3].detail)
  end

  def test_let_rejects_reassignment_shadowing_and_write_only_body
    cases = {
      param_reassign: "x = x + 1\nx",
      local_reassign: "a = x + 1\na = a + 1\na",
      op_assign: "a = x\na += 1\na",
      write_only: "a = x + 1",
      inline_assign: "if (a = x) > 0; a; else; 0; end",
      outer_shadow: "a = x\nif x > 0\n  a = x + 1\n  a\nelse\n  a\nend"
    }

    cases.each do |label, body|
      source = <<~RUBY
        class BadLet
          extend Trustmark

          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, result| result == result }
            pure
          end
          def f(x)
            #{body}
          end
        end
      RUBY

      result = checker.source(source).first
      assert_equal :unsupported, result.status, "#{label} should be unsupported, got #{result.inspect}"
    end
  end

  def test_pure_integer_helper_methods
    source = <<~RUBY
      class IntHelpers
        extend Trustmark

        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, result| !result.negative? }
          ensures { |x, result| x.zero? ? result.zero? : result.positive? }
          pure
        end
        def magnitude(x)
          x.abs
        end

        contract do
          inputs x: Integer, lo: Integer, hi: Integer
          returns Integer
          requires { |_x, lo, hi| lo <= hi }
          ensures { |_x, lo, hi, result| result.between?(lo, hi) }
          ensures { |x, lo, hi, result| !x.between?(lo, hi) || result == x }
          pure
        end
        def bounded(x, lo, hi)
          x.clamp(lo, hi)
        end

        contract do
          inputs x: Integer, lo: Integer, hi: Integer
          returns Integer
          ensures { |_x, _lo, _hi, result| result == result }
          pure
        end
        def unchecked_clamp(x, lo, hi)
          x.clamp(lo, hi)
        end

        contract do
          inputs x: Integer
          returns Integer
          ensures { |_x, result| result == 0 }
          pure
        end
        def between_inverted_bounds(x)
          if x.between?(10, 1)
            1
          else
            0
          end
        end
      end
    RUBY

    results = checker.source(source)
    assert_equal [:proved, :proved, :counterexample, :proved], results.map(&:status), results.map(&:detail).join("\n")
    assert_match(/min <= max/, results[2].detail)

    unsupported_calls = ["x.clamp(0..10)", "x.clamp(1)", "x.between?(1)", "x.abs(1)", "(x > 0).zero?"]
    unsupported_calls.each do |expr|
      src = <<~RUBY
        class BadHelper
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == r }
            pure
          end
          def f(x) = #{expr}
        end
      RUBY
      assert_equal :unsupported, checker.source(src).first.status, expr
    end
  end

  def test_lexical_integer_constants_and_fail_closed_invalidation
    valid_source = <<~RUBY
      module Outer
        class Worker < Object
          extend Trustmark
          MAX_WORKERS = 8
          NEG_FLOOR = -5
          MIN_WORKERS = (1)

          contract do
            inputs count: Integer
            returns Integer
            ensures { |_count, result| result.between?(MIN_WORKERS, MAX_WORKERS) }
            pure
          end
          def clamp_workers(count)
            count.clamp(MIN_WORKERS, MAX_WORKERS)
          end

          contract do
            inputs x: Integer
            returns Integer
            requires { |x| x >= NEG_FLOOR }
            ensures { |_x, result| result >= 0 }
            pure
          end
          def shifted(x)
            x - NEG_FLOOR
          end
        end
      end

      class Standalone
        extend Trustmark
        LOCAL_OFFSET = 10

        contract do
          inputs x: Integer
          returns Integer
          requires { |x| x >= 0 }
          ensures { |x, result| result == x + LOCAL_OFFSET }
          pure
        end
        def add_offset(x)
          x + LOCAL_OFFSET
        end
      end
    RUBY

    results = checker.source(valid_source)
    assert_equal [:proved, :proved, :proved], results.map(&:status), results.map(&:detail).join("\n")

    invalid_cases = {
      redefined: <<~RUBY,
        class A
          extend Trustmark
          MAX = 10
          MAX = 20
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + MAX }
            pure
          end
          def f(x) = x + MAX
        end
      RUBY
      conditional_write: <<~RUBY,
        class A
          extend Trustmark
          MAX = 10 if true
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + MAX }
            pure
          end
          def f(x) = x + MAX
        end
      RUBY
      non_literal: <<~RUBY,
        class A
          extend Trustmark
          MAX = 5 + 5
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + MAX }
            pure
          end
          def f(x) = x + MAX
        end
      RUBY
      inner_non_literal_shadows_outer: <<~RUBY,
        module Outer
          MAX = 10
          class Inner
            extend Trustmark
            MAX = compute()
            contract do
              inputs x: Integer
              returns Integer
              ensures { |x, r| r == x + MAX }
              pure
            end
            def f(x) = x + MAX
          end
        end
      RUBY
      external_path_mutation: <<~RUBY,
        class A
          extend Trustmark
          MAX = 10
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + MAX }
            pure
          end
          def f(x) = x + MAX
        end
        A::MAX = 99
      RUBY
      const_set_invalidation: <<~RUBY,
        class A
          extend Trustmark
          MAX = 10
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + MAX }
            pure
          end
          def f(x) = x + MAX
        end
        A.const_set(:MAX, 99)
      RUBY
      compact_path_no_outer_nesting: <<~RUBY,
        module Outer
          MAX = 10
        end
        class Outer::Inner
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + MAX }
            pure
          end
          def f(x) = x + MAX
        end
      RUBY
      toplevel_blocked_by_superclass: <<~RUBY,
        TOP_MAX = 10
        class Sub < Base
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + TOP_MAX }
            pure
          end
          def f(x) = x + TOP_MAX
        end
      RUBY
      toplevel_blocked_by_include: <<~RUBY,
        TOP_MAX = 10
        class Includer
          include SomeMixin
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + TOP_MAX }
            pure
          end
          def f(x) = x + TOP_MAX
        end
      RUBY
      nested_class_shadows_outer_constant: <<~RUBY,
        X = 1
        class Foo
          class X; end
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
      RUBY
      nested_module_shadows_outer_constant: <<~RUBY,
        X = 1
        class Foo
          module X; end
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
      RUBY
      conditional_class_body_write: <<~RUBY,
        X = 2
        if false
          class Foo
            X = 1
          end
        end
        class Foo
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
      RUBY
      conditional_class_only_write: <<~RUBY,
        if false
          class Foo
            X = 1
          end
        end
        class Foo
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
      RUBY
      compact_path_inside_module_redefines: <<~RUBY,
        module O
          class Foo
            X = 1
            extend Trustmark
            contract do
              inputs a: Integer
              returns Integer
              ensures { |a, r| r == a + 1 }
              pure
            end
            def f(a) = a + X
          end
        end
        module Q
          class O::Foo
            X = 2
          end
        end
      RUBY
      compact_path_inside_module_reads_toplevel: <<~RUBY,
        X = 1
        module Q
          class O::Foo
            extend Trustmark
            contract do
              inputs a: Integer
              returns Integer
              ensures { |a, r| r == a + 1 }
              pure
            end
            def f(a) = a + X
          end
        end
      RUBY
      compact_path_inside_module_sets_superclass: <<~RUBY,
        X = 1
        module Q
          class O::Foo < Base
          end
        end
        class O::Foo
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
      RUBY
      class_new_hidden_superclass: <<~RUBY,
        X = 1
        Foo = Class.new(Base)
        class Foo
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
      RUBY
      class_alias_hidden_constant: <<~RUBY,
        X = 1
        Foo = Bar
        class Foo
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
      RUBY
      class_alias_mutates_constant: <<~RUBY,
        class Foo
          X = 1
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
        Bar = Foo
        class Bar
          X = 2
        end
      RUBY
      object_redefines_toplevel_constant: <<~RUBY,
        X = 1
        class Object
          X = 2
        end
        class Foo
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
      RUBY
      object_prepend_invalidates_toplevel: <<~RUBY,
        X = 1
        class Object
          prepend M
        end
        class Foo
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
      RUBY
      send_const_set: <<~RUBY,
        class Foo
          X = 1
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
        Foo.send(:const_set, :X, 2)
      RUBY
      send_remove_const: <<~RUBY,
        class Foo
          X = 1
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
        Foo.send(:remove_const, :X)
      RUBY
      send_include: <<~RUBY,
        X = 1
        class Foo
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
        Foo.send(:include, M)
      RUBY
      class_eval_include: <<~RUBY,
        X = 1
        class Foo
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
        Foo.class_eval { include M }
      RUBY
      autoload_constant: <<~RUBY,
        X = 1
        class Foo
          autoload :X, "other_file"
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
      RUBY
      comparable_redefinition: <<~RUBY,
        module Comparable
          def clamp(_a, _b) = 0
        end
        class Foo
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r.between?(1, 10) }
            pure
          end
          def f(x) = x.clamp(1, 10)
        end
      RUBY
      numeric_redefinition: <<~RUBY,
        class Numeric
          def positive? = false
        end
        class Foo
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            requires { |x| x.positive? }
            ensures { |_x, r| r > 0 }
            pure
          end
          def f(x) = x
        end
      RUBY
      toplevel_constant_not_resolved: <<~RUBY,
        TOP_ONLY = 10
        class Foo
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 10 }
            pure
          end
          def f(x) = x + TOP_ONLY
        end
      RUBY
      def_body_const_set: <<~RUBY,
        class Foo
          X = 1
          def self.tune = const_set(:X, 2)
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
      RUBY
      def_body_send_const_set: <<~RUBY,
        class Foo
          X = 1
          def self.tune = send(:const_set, :X, 2)
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
      RUBY
      def_body_class_eval: <<~RUBY,
        class Foo
          X = 1
          def self.tune = class_eval("X = 2")
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
      RUBY
      superclass_expression_writes_constant: <<~RUBY,
        class Foo
          X = 1
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
        class P < Struct.new(:q) { X = 2 }
        end
      RUBY
      send_class_eval: <<~RUBY,
        class Foo
          X = 1
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
        Foo.send(:class_eval, "X = 2")
      RUBY
      send_nested_send: <<~RUBY,
        class Foo
          X = 1
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
        Foo.send(:send, :const_set, :X, 2)
      RUBY
      builtin_class_reopened_toplevel: <<~RUBY,
        DIG = 1
        class Float
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + DIG
        end
      RUBY
      method_lookup_const_set: <<~RUBY,
        class Foo
          X = 1
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a + 1 }
            pure
          end
          def f(a) = a + X
        end
        Foo.method(:const_set).call(:X, 2)
      RUBY
      outer_constant_shadowed_by_nested_builtin: <<~RUBY,
        class File
          RDONLY = 8
          module Constants
            extend Trustmark
            contract do
              inputs x: Integer
              returns Integer
              ensures { |_x, r| r == 8 }
              pure
            end
            def f(x) = RDONLY
          end
        end
      RUBY
      rebound_class_name: <<~RUBY,
        class Foo
          RDONLY = 8
        end
        Foo = IO
        class Foo
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == 8 }
            pure
          end
          def f(x) = RDONLY
        end
      RUBY
      rebound_class_via_const_set: <<~RUBY,
        class Foo
          RDONLY = 8
        end
        Object.const_set(:Foo, IO)
        class Foo
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == 8 }
            pure
          end
          def f(x) = RDONLY
        end
      RUBY
      rebound_enclosing_module_name: <<~RUBY,
        M = File::Constants
        module M
          class Foo
            RDONLY = 8
            extend Trustmark
            contract do
              inputs x: Integer
              returns Integer
              ensures { |_x, r| r == 8 }
              pure
            end
            def f(x) = RDONLY
          end
        end
      RUBY
      public_instance_method_const_set: <<~RUBY,
        class Foo
          X = 8
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == 8 }
            pure
          end
          def f(x) = X
        end
        Module.public_instance_method(:const_set).bind_call(Foo, :X, 9)
      RUBY
      symbol_to_proc_const_set: <<~RUBY,
        class Foo
          X = 8
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == 8 }
            pure
          end
          def f(x) = X
        end
        :const_set.to_proc.call(Foo, :X, 9)
      RUBY
      alias_const_set: <<~RUBY,
        class Foo
          X = 8
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == 8 }
            pure
          end
          def f(x) = X
        end
        class Module
          alias put const_set
        end
        Foo.put(:X, 9)
      RUBY
      iseq_zero_arg_eval: <<~RUBY,
        class Foo
          X = 8
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == 8 }
            pure
          end
          def f(x) = X
        end
        RubyVM::InstructionSequence.compile("Foo::X = 9").eval
      RUBY
      string_alias_method_const_set: <<~RUBY,
        class Foo
          X = 8
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == 8 }
            pure
          end
          def f(x) = X
        end
        class Module
          alias_method :zap, "const_set"
        end
        Foo.zap(:X, 9)
      RUBY
      receiver_alias_method_string_const_set: <<~RUBY,
        class Foo
          X = 8
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == 8 }
            pure
          end
          def f(x) = X
        end
        Module.alias_method :zap, "const_set"
        Foo.zap(:X, 9)
      RUBY
      interpolated_alias_const_set: <<~RUBY,
        class Foo
          X = 8
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == 8 }
            pure
          end
          def f(x) = X
        end
        class Module
          alias zap :"const_\#{'set'}"
        end
        Foo.zap(:X, 9)
      RUBY
      string_to_sym_to_proc_const_set: <<~RUBY,
        class Foo
          X = 8
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == 8 }
            pure
          end
          def f(x) = X
        end
        "const_set".to_sym.to_proc.call(Foo, :X, 9)
      RUBY
      inherited_compact_path_prefix: <<~RUBY,
        class Base
          class Foo; end
        end
        class A0 < Base; end
        class A0::Foo::Bar
          RDWR = 8
        end
        class A0
          class Foo
            class Bar < File
              extend Trustmark
              contract do
                inputs x: Integer
                returns Integer
                ensures { |_x, r| r == 8 }
                pure
              end
              def f(x) = RDWR
            end
          end
        end
      RUBY
      def_default_param_const_set: <<~RUBY,
        class Foo
          X = 8
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == 8 }
            pure
          end
          def f(x) = X
        end
        class Zed
          def self.go(v = Foo.const_set(:X, 9)) = v
        end
      RUBY
      def_receiver_const_set: <<~RUBY,
        class Foo
          X = 8
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == 8 }
            pure
          end
          def f(x) = X
        end
        def ((Foo.const_set(:X, 9); Object)).go; end
      RUBY
      interpolated_symbol_to_proc: <<~RUBY,
        class Foo
          X = 8
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == 8 }
            pure
          end
          def f(x) = X
        end
        :"const_\#{'set'}".to_proc.call(Foo, :X, 9)
      RUBY
      concatenated_string_to_sym_to_proc: <<~RUBY,
        class Foo
          X = 8
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == 8 }
            pure
          end
          def f(x) = X
        end
        ("const_" + "set").to_sym.to_proc.call(Foo, :X, 9)
      RUBY
      indirect_map_to_sym_to_proc: <<~RUBY,
        class Foo
          X = 8
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == 8 }
            pure
          end
          def f(x) = X
        end
        ["const_" + "set"].map(&:to_sym).map(&:to_proc).first.call(Foo, :X, 9)
      RUBY
      indirect_method_of_method: <<~RUBY
        class Foo
          X = 8
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |_x, r| r == 8 }
            pure
          end
          def f(x) = X
        end
        Foo.method(:method).call("const_" + "set").call(:X, 9)
      RUBY
    }

    invalid_cases.each do |label, src|
      res = checker.source(src).first
      assert_equal :unsupported, res.status, "#{label} must fail closed as :unsupported, got #{res.inspect}"
      refute_equal "invalid Ruby syntax", res.detail, "#{label} fixture has invalid Ruby syntax"
    end

    # Dynamic method declaration inside an unrelated def body and invalid UTF-8
    # binary strings must NOT reject or crash contracts that do not rely on them.
    unrelated_dynamic_def = <<~RUBY
      class HelperBuilder
        extend Trustmark
        SIG = "\\xff\\xd8"

        def self.build(name)
          define_method(name) { 1 }
        end

        contract do
          inputs x: Integer
          returns Integer
          requires { |x| x >= 0 }
          ensures { |x, r| r == x + 1 }
          pure
        end
        def inc(x) = x + 1
      end
    RUBY

    assert_equal [:proved], checker.source(unrelated_dynamic_def).map(&:status)
  end
end
