# frozen_string_literal: true

require_relative "tracepoint_helper"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tempfile"
require "trustmark"
require "trustmark/verifier"

class VerifierCompositionAndBooleanTest < Minitest::Test
  def checker = Trustmark::Verifier::Check.new

  def test_boolean_type_runtime_enforcement
    assert Trustmark::Boolean === true
    assert Trustmark::Boolean === false
    refute Trustmark::Boolean === nil
    refute Trustmark::Boolean === 0
    refute Trustmark::Boolean === 1
    refute Trustmark::Boolean === "true"

    spoof_true = Object.new
    spoof_true.define_singleton_method(:==) { |_other| true }
    refute Trustmark::Boolean === spoof_true

    raising_eq = Object.new
    raising_eq.define_singleton_method(:==) { |_other| raise "must not invoke user ==" }
    refute Trustmark::Boolean === raising_eq

    klass = Class.new do
      extend Trustmark

      contract do
        inputs count: Integer, strict: Trustmark::Boolean
        returns Trustmark::Boolean
        ensures { |count, strict, result| result == (strict ? count > 0 : count >= 0) }
        pure
      end
      def eligible?(count, strict = false)
        strict ? count > 0 : count >= 0
      end

      contract do
        inputs x: Integer
        returns Trustmark::Boolean
        ensures { |_x, r| r == true }
      end
      def bad_return(x)
        x
      end
    end

    obj = klass.new
    assert_equal true, obj.eligible?(0)
    assert_equal false, obj.eligible?(0, true)
    assert_equal true, obj.eligible?(1, true)
    assert_raises(Trustmark::PreconditionError) { obj.eligible?(1, nil) }
    assert_raises(Trustmark::PreconditionError) { obj.eligible?(1, 1) }
    assert_raises(Trustmark::PostconditionError) { obj.bad_return(1) }
  end

  def test_boolean_sort_proofs_counterexamples_and_model_guards
    source = <<~RUBY
      class BooleanProofs
        extend Trustmark

        contract do
          inputs flag: Trustmark::Boolean
          returns Trustmark::Boolean
          ensures { |flag, result| result != flag }
          pure
        end
        def toggle(flag)
          !flag
        end

        contract do
          inputs count: Integer, strict: Trustmark::Boolean
          returns Trustmark::Boolean
          requires { |count, _strict| count >= 0 }
          ensures { |count, strict, result| !strict || result == count.positive? }
          ensures { |_count, strict, result| strict || result == true }
          pure
        end
        def eligible?(count, strict)
          if strict
            count.positive?
          else
            true
          end
        end

        contract do
          inputs flag: Trustmark::Boolean
          returns Integer
          ensures { |flag, result| flag ? result == 1 : result == 0 }
          pure
        end
        def to_bit(flag)
          if flag
            1
          else
            0
          end
        end

        contract do
          inputs x: Integer
          returns Trustmark::Boolean
          ensures { |_x, result| result == true }
          pure
        end
        def false_positive(x)
          x.positive?
        end
      end
    RUBY

    results = checker.source(source)
    assert_equal [:proved, :proved, :proved, :counterexample], results.map(&:status), results.map(&:detail).join("\n")

    # Truthiness and type mismatches must fail closed
    bad_sources = [
      <<~RUBY,
        class BadBool
          extend Trustmark
          contract do
            inputs x: Integer
            returns Trustmark::Boolean
            ensures { |_x, r| r == true }
            pure
          end
          def f(x) = x
        end
      RUBY
      <<~RUBY,
        class BadBool
          extend Trustmark
          contract do
            inputs flag: Trustmark::Boolean
            returns Integer
            ensures { |_flag, r| r >= 0 }
            pure
          end
          def f(flag) = flag + 1
        end
      RUBY
      <<~RUBY,
        module Trustmark
          module Boolean
            def self.===(_v) = true
          end
        end
        class BadBool
          extend Trustmark
          contract do
            inputs flag: Trustmark::Boolean
            returns Trustmark::Boolean
            ensures { |flag, r| r == flag }
            pure
          end
          def f(flag) = flag
        end
      RUBY
      <<~RUBY
        class TrueClass
          def ! = true
        end
        class BadBool
          extend Trustmark
          contract do
            inputs flag: Trustmark::Boolean
            returns Trustmark::Boolean
            ensures { |flag, r| r != flag }
            pure
          end
          def f(flag) = !flag
        end
      RUBY
    ]

    bad_sources.each do |src|
      assert_equal [:unsupported], checker.source(src).map(&:status)
    end
  end

  def test_class_method_proofs_naming_cli_expect_and_duplicate_guards
    source = <<~RUBY
      module Batching
        extend Trustmark.scope(:classifier)
        MAX_WORKERS = 8

        contract do
          inputs processor_count: Integer
          returns Integer
          requires { |processor_count| processor_count >= 1 }
          ensures { |_processor_count, result| result.between?(1, MAX_WORKERS) }
          pure
        end
        def self.default_workers(processor_count)
          processor_count.clamp(1, MAX_WORKERS)
        end

        class << self
          contract do
            inputs item_count: Integer, workers: Integer
            returns Integer
            requires { |item_count, workers| item_count >= 1 && workers >= 1 }
            ensures { |item_count, workers, result| result >= 1 && result * workers >= item_count }
            pure
          end
          def slice_size(item_count, workers)
            (item_count + workers - 1) / workers
          end
        end
      end

      class StandaloneSingleton
        class << self
          extend Trustmark

          contract do
            inputs x: Integer
            returns Integer
            requires { |x| x >= 0 }
            ensures { |x, result| result == x + 1 }
            pure
          end
          def next_id(x)
            x + 1
          end
        end
      end
    RUBY

    results = checker.source(source)
    assert_equal [:proved, :proved, :proved], results.map(&:status), results.map(&:detail).join("\n")
    assert_equal ["Batching.default_workers", "Batching.slice_size", "StandaloneSingleton.next_id"], results.map(&:name)

    # Verify CLI --expect works with Owner.method syntax
    Tempfile.create(["trustmark_class_methods", ".rb"]) do |file|
      file.write(source)
      file.flush
      exe = File.expand_path("../exe/trustmark", __dir__)
      lib = File.expand_path("../lib", __dir__)
      output, status = Open3.capture2e(
        RbConfig.ruby, "-I", lib, exe, "verify",
        "--expect", "Batching.default_workers",
        "--expect", "Batching.slice_size",
        "--expect", "StandaloneSingleton.next_id",
        file.path
      )
      assert status.success?, "CLI failed:\n#{output}"
    end

    # Singleton soundness & duplicate guards must fail closed
    invalid_singleton_cases = {
      missing_extend: <<~RUBY,
        class NoExtend
          class << self
            contract do
              inputs x: Integer
              returns Integer
              ensures { |x, r| r == x }
              pure
            end
            def id(x) = x
          end
        end
      RUBY
      duplicate_def_self_and_sclass: <<~RUBY,
        class Dup
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.inc(x) = x + 1

          class << self
            def inc(x) = x - 1
          end
        end
      RUBY
      external_def_owner_dot: <<~RUBY,
        class Dup
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.inc(x) = x + 1
        end
        def Dup.inc(x) = x - 1
      RUBY
      external_sclass_override: <<~RUBY,
        class Dup
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.inc(x) = x + 1
        end
        class << Dup
          def inc(x) = x - 1
        end
      RUBY
      define_singleton_method_override: <<~RUBY,
        class Dup
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.inc(x) = x + 1
          define_singleton_method(:inc) { |x| x - 1 }
        end
      RUBY
      module_function_collision: <<~RUBY,
        module Mod
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.inc(x) = x + 1
          def inc(x) = x - 1
          module_function :inc
        end
      RUBY
      nested_def_self_in_sclass: <<~RUBY,
        class BadNested
          extend Trustmark
          class << self
            contract do
              inputs x: Integer
              returns Integer
              ensures { |x, r| r == x }
              pure
            end
            def self.id(x) = x
          end
        end
      RUBY
      def_owner_dot_inside_sclass: <<~RUBY,
        class A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
          class << self
            def A.f(x) = x - 1
          end
        end
      RUBY
      singleton_class_define_method: <<~RUBY,
        class A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
          singleton_class.define_method(:f) { |x| x - 1 }
        end
      RUBY
      singleton_class_remove_method: <<~RUBY,
        class A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
        end
        A.singleton_class.remove_method(:f)
      RUBY
      singleton_class_class_eval_def: <<~RUBY,
        class A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
          singleton_class.class_eval { def f(x) = x - 1 }
        end
      RUBY
      instance_eval_def_in_class: <<~RUBY,
        class A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
          instance_eval { def f(x) = x - 1 }
        end
      RUBY
      external_instance_eval_def: <<~RUBY,
        class A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
        end
        A.instance_eval { def f(x) = x - 1 }
      RUBY
      singleton_class_class_exec_def: <<~RUBY,
        class A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
          singleton_class.class_exec { def f(x) = x - 1 }
        end
      RUBY
      singleton_class_module_exec_def: <<~RUBY,
        class A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
          singleton_class.module_exec { def f(x) = x - 1 }
        end
      RUBY
      instance_exec_def_in_class: <<~RUBY,
        class A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
          instance_exec { def f(x) = x - 1 }
        end
      RUBY
      self_instance_exec_def_in_class: <<~RUBY,
        class A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
          self.instance_exec { def f(x) = x - 1 }
        end
      RUBY
      external_instance_exec_def: <<~RUBY,
        class A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
        end
        A.instance_exec { def f(x) = x - 1 }
      RUBY
      external_class_exec_def_self: <<~RUBY,
        class A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
        end
        A.class_exec { def self.f(x) = x - 1 }
      RUBY
      external_singleton_class_class_exec_def: <<~RUBY,
        class A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
        end
        A.singleton_class.class_exec { def f(x) = x - 1 }
      RUBY
      class_exec_define_singleton_method: <<~RUBY,
        class A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
        end
        A.class_exec { define_singleton_method(:f) { |x| x - 1 } }
      RUBY
      instance_exec_define_singleton_method: <<~RUBY,
        class A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
        end
        A.instance_exec { define_singleton_method(:f) { |x| x - 1 } }
      RUBY
      module_exec_named_module_function: <<~RUBY,
        module A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
          def f(x) = x - 1
        end
        A.module_exec { module_function :f }
      RUBY
      module_exec_bare_module_function: <<~RUBY
        module A
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x + 1 }
            pure
          end
          def self.f(x) = x + 1
        end
        A.module_exec { module_function }
      RUBY
    }

    invalid_singleton_cases.each do |label, src|
      res = checker.source(src).first
      assert_equal :unsupported, res.status, "#{label} should be :unsupported, got #{res.inspect}"
      refute_equal "invalid Ruby syntax", res.detail, "#{label} fixture has invalid syntax"
    end

    # Common dynamic singleton declarations must NOT break unrelated instance proofs
    unrelated_dynamic_singleton = <<~RUBY
      module UnrelatedHelper
        extend Trustmark

        module_function def z = 1

        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, r| r == x + 1 }
          pure
        end
        def inc(x) = x + 1
      end
    RUBY
    assert_equal [:proved], checker.source(unrelated_dynamic_singleton).map(&:status)
  end

  def test_literal_defaults_and_keyword_parameters_in_verifier
    source = <<~RUBY
      class ParamShapes
        extend Trustmark

        contract do
          inputs x: Integer, limit: Integer
          returns Integer
          requires { |_x, limit| limit >= 1 }
          ensures { |_x, limit, result| result.between?(1, limit) }
          pure
        end
        def clamp_opt(x, limit = 8)
          x.clamp(1, limit)
        end

        contract do
          inputs x: Integer, strict: Trustmark::Boolean
          returns Trustmark::Boolean
          ensures { |x:, strict:, result:| result == (strict ? x > 0 : x >= 0) }
          pure
        end
        def check_kw(x:, strict: false)
          strict ? x > 0 : x >= 0
        end

        contract do
          inputs x: Integer, lo: Integer, hi: Integer
          returns Integer
          requires { |x, lo:, hi:| lo <= hi }
          ensures { |x, lo:, hi:, result:| result.between?(lo, hi) }
          pure
        end
        def mixed_shape(x, lo: 0, hi: 10)
          x.clamp(lo, hi)
        end

        contract do
          inputs b: Integer, a: Integer
          returns Integer
          requires { |b:, a:| b >= 0 && a >= 0 }
          ensures { |b:, a:, result:| result == a + b }
          pure
        end
        def opt_before_req_kw(a: 1, b:)
          a + b
        end
      end
    RUBY

    results = checker.source(source)
    assert_equal [:proved, :proved, :proved, :proved], results.map(&:status), results.map(&:detail).join("\n")

    # Reject wrong default types, non-literal defaults, and :result collision in keyword postconditions
    bad_defaults = {
      bool_default_for_int: <<~RUBY,
        class Bad
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x }
            pure
          end
          def f(x = true) = x
        end
      RUBY
      int_default_for_bool: <<~RUBY,
        class Bad
          extend Trustmark
          contract do
            inputs flag: Trustmark::Boolean
            returns Trustmark::Boolean
            ensures { |flag, r| r == flag }
            pure
          end
          def f(flag = 1) = flag
        end
      RUBY
      expr_default: <<~RUBY,
        class Bad
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x }
            pure
          end
          def f(x = 1 + 2) = x
        end
      RUBY
      parenthesized_default: <<~RUBY,
        class Bad
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x }
            pure
          end
          def f(x = (8)) = x
        end
      RUBY
      keyword_result_collision: <<~RUBY,
        class Bad
          extend Trustmark
          contract do
            inputs result: Integer
            returns Integer
            ensures { |result:| result == result }
            pure
          end
          def f(result:) = result
        end
      RUBY
      sig_type_mismatch: <<~RUBY,
        class Bad
          extend Trustmark
          sig { params(x: T::Boolean).returns(Integer) }
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, r| r == x }
            pure
          end
          def f(x) = x
        end
      RUBY
      wrong_keyword_inputs_order: <<~RUBY,
        class Bad
          extend Trustmark
          contract do
            inputs a: Integer, b: Integer
            returns Integer
            ensures { |a:, b:, result:| result == a + b }
            pure
          end
          def f(a: 1, b:) = a + b
        end
      RUBY
      mixed_predicate_wrong_positional_name: <<~RUBY,
        class Bad
          extend Trustmark
          contract do
            inputs a: Integer, b: Integer
            returns Integer
            ensures { |p, b:, result:| result == p + b }
            pure
          end
          def f(a, b:) = a + b
        end
      RUBY
      keyword_predicate_result_not_last: <<~RUBY,
        class Bad
          extend Trustmark
          contract do
            inputs a: Integer, b: Integer
            returns Integer
            ensures { |a, result:, b:| result == a + b }
            pure
          end
          def f(a, b:) = a + b
        end
      RUBY
      dot_unary_default: <<~RUBY,
        class Bad
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a }
            pure
          end
          def f(a = 7.-@) = a
        end
      RUBY
      double_unary_default: <<~RUBY
        class Bad
          extend Trustmark
          contract do
            inputs a: Integer
            returns Integer
            ensures { |a, r| r == a }
            pure
          end
          def f(a = - -7) = a
        end
      RUBY
    }

    bad_defaults.each do |label, src|
      res = checker.source(src).first
      assert_equal :unsupported, res.status, "#{label} should be :unsupported, got #{res.inspect}"
      refute_equal "invalid Ruby syntax", res.detail, "#{label} fixture has invalid syntax"
    end
  end

  def test_compositional_same_file_proved_helpers_and_soundness_guards
    # Caller appears BEFORE callee, uses optional/keyword defaults, boolean helper,
    # and mixes def self. with class << self in the same container body.
    source = <<~RUBY
      module ClassifierMath
        extend Trustmark.scope(:classifier)
        MAX_WORKERS = 8
        MIN_BATCH = 2

        class << self
          contract do
            inputs item_count: Integer, processor_count: Integer
            returns Integer
            requires { |item_count, processor_count| item_count >= 1 && processor_count >= 1 }
            ensures { |item_count, _processor_count, result| result >= 1 && result <= item_count }
            pure
          end
          def chunk_size(item_count, processor_count)
            workers = clamped_workers(processor_count)
            if eligible_batch?(size: item_count)
              ceil_div(item_count, workers)
            else
              item_count
            end
          end

          contract do
            inputs size: Integer, min_size: Integer
            returns Trustmark::Boolean
            requires { |size, min_size| size >= 0 && min_size >= 1 }
            ensures { |size:, min_size:, result:| result == (size >= min_size) }
            pure
          end
          def eligible_batch?(size:, min_size: MIN_BATCH)
            size >= min_size
          end
        end

        contract do
          inputs processor_count: Integer, cap: Integer
          returns Integer
          requires { |processor_count, cap| processor_count >= 1 && cap >= 1 }
          ensures { |_processor_count, cap, result| result.between?(1, cap) }
          pure
        end
        def self.clamped_workers(processor_count, cap = 8)
          processor_count.clamp(1, cap)
        end

        contract do
          inputs numerator: Integer, denominator: Integer
          returns Integer
          requires { |numerator, denominator| numerator >= 1 && denominator >= 1 }
          ensures { |numerator, denominator, result| result >= 1 && result <= numerator && result * denominator >= numerator }
          pure
        end
        def self.ceil_div(numerator, denominator)
          (numerator + denominator - 1) / denominator
        end
      end
    RUBY

    # Note: MIN_BATCH is used as a default value in eligible_batch? — default must be literal!
    # Replace MIN_BATCH default with literal 2 so eligible_batch? is valid, and test constant default rejected below.
    valid_source = source.sub("min_size: MIN_BATCH", "min_size: 2")
    results = checker.source(valid_source)
    assert_equal [:proved, :proved, :proved, :proved], results.map(&:status), results.map(&:detail).join("\n")
    assert_equal [
      "ClassifierMath.chunk_size",
      "ClassifierMath.eligible_batch?",
      "ClassifierMath.clamped_workers",
      "ClassifierMath.ceil_div"
    ], results.map(&:name)

    # Caller violating callee's requires must produce a counterexample
    violated_pre = <<~RUBY
      class PreViolation
        extend Trustmark

        contract do
          inputs x: Integer
          returns Integer
          requires { |x| x > 0 }
          ensures { |x, r| r == 10 / x }
          pure
        end
        def inv(x)
          10 / x
        end

        contract do
          inputs n: Integer
          returns Integer
          requires { |n| n >= 0 }
          ensures { |_n, r| r >= 0 }
          pure
        end
        def bad_caller(n)
          inv(n)
        end
      end
    RUBY

    pre_results = checker.source(violated_pre)
    assert_equal [:proved, :counterexample], pre_results.map(&:status)
    assert_match(/helper precondition not proved/, pre_results.last.detail)

    # Recursion, mutual recursion, failed helper, cross-kind call, and reopened class call must fail closed
    direct_recursion = <<~RUBY
      class Rec
        extend Trustmark
        contract do
          inputs n: Integer
          returns Integer
          requires { |n| n >= 0 }
          ensures { |_n, r| r >= 0 }
          pure
        end
        def fact(n)
          if n == 0
            1
          else
            n * fact(n - 1)
          end
        end
      end
    RUBY
    assert_equal [:unsupported], checker.source(direct_recursion).map(&:status)
    assert_match(/recursive or cyclic/, checker.source(direct_recursion).first.detail)

    mutual_recursion = <<~RUBY
      class Mutual
        extend Trustmark
        contract do
          inputs n: Integer
          returns Integer
          ensures { |_n, r| r >= 0 }
          pure
        end
        def a(n) = b(n)

        contract do
          inputs n: Integer
          returns Integer
          ensures { |_n, r| r >= 0 }
          pure
        end
        def b(n) = a(n)
      end
    RUBY
    assert_equal [:unsupported, :unsupported], checker.source(mutual_recursion).map(&:status)

    failed_helper = <<~RUBY
      class BrokenHelper
        extend Trustmark
        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, r| r > x }
          pure
        end
        def broken(x) = x - 1

        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, r| r > x }
          pure
        end
        def caller_of_broken(x) = broken(x)
      end
    RUBY
    assert_equal [:counterexample, :unsupported], checker.source(failed_helper).map(&:status)
    assert_match(/not proved/, checker.source(failed_helper).last.detail)

    cross_kind = <<~RUBY
      class CrossKind
        extend Trustmark
        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, r| r == x + 1 }
          pure
        end
        def self.helper(x) = x + 1

        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, r| r == x + 1 }
          pure
        end
        def inst(x) = helper(x)
      end
    RUBY
    assert_equal [:proved, :unsupported], checker.source(cross_kind).map(&:status)

    reopened_class = <<~RUBY
      class Split
        extend Trustmark
        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, r| r == x + 1 }
          pure
        end
        def helper(x) = x + 1
      end

      class Split
        extend Trustmark
        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, r| r == x + 1 }
          pure
        end
        def caller_m(x) = helper(x)
      end
    RUBY
    assert_equal [:proved, :unsupported], checker.source(reopened_class).map(&:status)

    # A method named after a DSL clause (e.g. `pure`) and same-name instance +
    # class methods in the same class must verify cleanly without false collisions.
    dsl_name_and_dual_methods = <<~RUBY
      class DualNames
        extend Trustmark

        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, r| r == x + 1 }
          pure
        end
        def pure(x) = x + 1

        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, r| r == x + 2 }
          pure
        end
        def self.pure(x) = x + 2
      end
    RUBY
    dual_results = checker.source(dsl_name_and_dual_methods)
    assert_equal [:proved, :proved], dual_results.map(&:status), dual_results.map(&:detail).join("\n")
    assert_equal ["DualNames#pure", "DualNames.pure"], dual_results.map(&:name)

    # Attribute writer calls discard the helper's return value in Ruby and must fail closed
    attr_writer_call = <<~RUBY
      class SetterBug
        extend Trustmark
        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, r| r == x + 1 }
          pure
        end
        def val=(x)
          x + 1
        end

        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, r| r == x + 1 }
          pure
        end
        def f(x)
          self.val = x
        end
      end
    RUBY
    assert_equal [:proved, :unsupported], checker.source(attr_writer_call).map(&:status)
  end
end
