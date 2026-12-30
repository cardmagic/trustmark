# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "rbconfig"
require "tempfile"
require_relative "../lib/trustmark/verifier"

class StatefulContractsTest < Minitest::Test
  LIB = File.expand_path("../lib", __dir__)

  def test_snapshot_and_ensures_verify_state_transitions
    klass = Class.new do
      extend Trustmark

      attr_reader :total, :counts

      def initialize
        @total = 0
        @counts = Hash.new(0)
      end

      contract do
        runtime_only
        requires { |_cat, n| n > 0 }
        snapshot { |cat, _n| { total: @total, cat: @counts[cat] } }
        ensures { |cat, n, result, before| result == @total && @total == before[:total] + n && @counts[cat] == before[:cat] + n }
        ensures { |_cat, _n, result| result > 0 }
      end
      def add(cat, n)
        @counts[cat] += n
        @total += n
      end

      contract do
        runtime_only
        snapshot { @total }
        ensures { |result, before| result == before && @total == 0 }
      end
      def reset
        old = @total
        @total = 0
        @counts.clear
        old
      end

      contract do
        runtime_only
        snapshot { @total }
        ensures { |_n, _result, before| @total == before + 1 }
      end
      def broken_increment(n)
        @total += n
      end
    end

    obj = klass.new
    assert_equal 3, obj.add(:spam, 3)
    assert_equal 5, obj.add(:ham, 2)
    assert_raises(Trustmark::PreconditionError) { obj.add(:spam, 0) }
    assert_equal 5, obj.reset
    assert_equal 0, obj.total
    assert_raises(Trustmark::PostconditionError) { obj.broken_increment(2) }
  end

  def test_snapshot_and_guard_with_optional_and_keyword_parameters
    klass = Class.new do
      extend Trustmark

      attr_accessor :total, :legacy

      def initialize(legacy: false)
        @total = 0
        @legacy = legacy
      end

      contract do
        runtime_only
        guard { !@legacy }
        requires { |amount, scale:| amount > 0 && scale > 0 }
        snapshot { |amount, scale:| { total: @total, delta: amount * scale } }
        ensures { |amount, scale:, result:, before:| result == before[:total] + (amount * scale) && @total == before[:total] + before[:delta] }
      end
      def accumulate(amount = 1, scale: 2)
        @total += amount * scale
      end
    end

    checked = klass.new(legacy: false)
    assert_equal 2, checked.accumulate
    assert_equal 11, checked.accumulate(3, scale: 3)
    assert_raises(Trustmark::PreconditionError) { checked.accumulate(-1, scale: 2) }

    legacy = klass.new(legacy: true)
    assert_equal(-2, legacy.accumulate(-1, scale: 2))
  end

  def test_guard_with_arguments_skips_all_checks_when_falsy
    events = []
    klass = Class.new do
      extend Trustmark

      invariant do
        check do
          events << :invariant
          @value >= 0
        end
      end

      def initialize
        @value = 0
      end

      contract do
        runtime_only
        guard { |x| x != :bypass }
        requires do |x|
          events << :requires
          x.is_a?(Integer) && x > 0
        end
        snapshot do
          events << :snapshot
          @value
        end
        ensures do |_x, _result, before|
          events << :ensures
          @value > before
        end
      end
      def apply(x)
        return :skipped if x == :bypass

        @value += x
      end
    end

    obj = klass.new
    assert_equal :skipped, obj.apply(:bypass)
    assert_empty events

    assert_equal 5, obj.apply(5)
    assert_equal %i[requires snapshot ensures invariant], events
  end

  def test_invariants_apply_to_methods_declared_before_and_after
    klass = Class.new do
      extend Trustmark

      attr_accessor :a, :b, :total, :legacy

      def initialize
        @a = 0
        @b = 0
        @total = 0
        @legacy = false
      end

      contract do
        runtime_only
        requires { |n, _corrupt_total| n >= 0 }
      end
      def add_before_invariant(n, corrupt_total)
        @a += n
        @total += corrupt_total ? n + 1 : n
      end

      invariant do
        guard { !@legacy }
        check { @a >= 0 && @b >= 0 }
        check { @total == @a + @b }
      end

      contract do
        runtime_only
        requires { |n, _corrupt_total| n >= 0 }
      end
      def add_after_invariant(n, corrupt_total)
        @b += n
        @total += corrupt_total ? n + 1 : n
      end
    end

    assert_equal 1, klass.trustmark_invariants.length

    obj = klass.new
    obj.add_before_invariant(2, false)
    obj.add_after_invariant(3, false)
    assert_equal 5, obj.total

    assert_raises(Trustmark::InvariantError) { obj.add_before_invariant(1, true) }
    obj.total = obj.a + obj.b
    assert_raises(Trustmark::InvariantError) { obj.add_after_invariant(1, true) }

    obj.legacy = true
    obj.add_after_invariant(1, true)
  end

  def test_exceptions_propagate_without_running_ensures_or_invariants
    ran_after = false
    klass = Class.new do
      extend Trustmark

      invariant do
        check do
          ran_after = true
          false
        end
      end

      contract do
        runtime_only
        snapshot { :before }
        ensures do |_result, _before|
          ran_after = true
          false
        end
      end
      def boom
        raise ArgumentError, "real error"
      end
    end

    error = assert_raises(ArgumentError) { klass.new.boom }
    assert_equal "real error", error.message
    refute ran_after
  end

  def test_declaration_errors_for_invalid_stateful_and_invariant_clauses
    assert_raises(Trustmark::DeclarationError) do
      Trustmark::Contract.new do
        pure
        runtime_only
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      Trustmark::Contract.new do
        runtime_only
        pure
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      Trustmark::Contract.new { runtime_only {} }
    end

    assert_raises(Trustmark::DeclarationError) do
      Trustmark::Contract.new do
        guard { true }
        guard { false }
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      Trustmark::Contract.new do
        snapshot { 1 }
        snapshot { 2 }
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      Trustmark::Invariant.new {}
    end

    assert_raises(Trustmark::DeclarationError) do
      Trustmark::Invariant.new { check { |x| x > 0 } }
    end

    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { runtime_only }
        invariant { check { true } }
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract do
          runtime_only
          snapshot { 1 }
          ensures { |x, r, b, extra| x && r && b && extra }
        end
        def f(x) = x
      end
    end
  end

  def test_disabled_mode_does_not_evaluate_invariant_or_stateful_contract_blocks
    script = <<~RUBY
      require "trustmark-runtime"

      class InertStateful
        extend Trustmark.scope(:inert_stateful)

        invariant do
          raise "invariant block evaluated in disabled mode"
        end

        contract do
          raise "contract block evaluated in disabled mode"
        end
        def bump(x)
          x + 1
        end
      end

      abort "should be disabled" if InertStateful.trustmark_enabled?
      abort "invariants should be empty" unless InertStateful.trustmark_invariants.empty?
      abort "bump failed" unless InertStateful.new.bump(2) == 3
    RUBY

    output, status = Open3.capture2e(RbConfig.ruby, "-I", LIB, "-e", script)
    assert status.success?, "subprocess failed:\n#{output}"
  end

  def test_stateful_contracts_and_invariants_work_with_class_methods_reserved_keywords_and_sorbet
    klass = Class.new do
      extend Trustmark

      class << self
        attr_accessor :counter

        invariant do
          check { @counter >= 0 }
        end

        contract do
          runtime_only
          snapshot { @counter }
          ensures { |delta, _result, before| @counter == before + delta }
        end
        def bump(delta)
          @counter += delta
        end
      end

      @counter = 0

      contract do
        runtime_only
        guard { |if:| if_arg = binding.local_variable_get(:if); if_arg > 0 }
        snapshot { @last }
        ensures { |if:, result:, before:| result == if_val(binding.local_variable_get(:if), before) }
      end
      def with_reserved(if: 1)
        @last = binding.local_variable_get(:if)
      end

      def if_val(val, _before)
        val
      end
    end

    klass.bump(3)
    assert_equal 3, klass.counter
    assert_raises(Trustmark::InvariantError) { klass.bump(-10) }

    obj = klass.new
    assert_equal 5, obj.with_reserved(if: 5)
    assert_equal(-1, obj.with_reserved(if: -1))

    script = <<~RUBY
      require "sorbet-runtime"
      require "trustmark"

      class SignedStateful
        extend T::Sig
        extend Trustmark

        invariant do
          check { @balance >= 0 }
        end

        def initialize
          @balance = 0
        end

        contract do
          runtime_only
          snapshot { @balance }
          ensures { |amount, result, before| result == @balance && @balance == before + amount }
        end
        sig { params(amount: Integer).returns(Integer) }
        def deposit(amount)
          @balance += amount
        end
      end

      acct = SignedStateful.new
      abort "deposit failed" unless acct.deposit(10) == 10
      begin
        acct.deposit(-20)
        abort "invariant did not fire on signed method"
      rescue Trustmark::InvariantError
        nil
      end
    RUBY

    Tempfile.create(["trustmark_signed_stateful", ".rb"]) do |file|
      file.write(script)
      file.flush
      output, status = Open3.capture2e(RbConfig.ruby, "-I", LIB, file.path)
      assert status.success?, "subprocess failed:\n#{output}"
    end
  end

  def test_verifier_skips_runtime_only_and_invariant_in_mixed_file_and_fails_closed_on_conflicts
    verifier = Trustmark::Verifier::Check.new
    mixed_source = <<~RUBY
      class MixedClassifier
        extend Trustmark.scope(:classifier)

        invariant do
          guard { @valid }
          check { @count >= 0 }
        end

        contract do
          runtime_only
          guard { @valid }
          snapshot { @count }
          ensures { |_result, before| @count == before + 1 }
        end
        def train_one
          @count += 1
        end

        class << self
          contract do
            runtime_only
            ensures { |_items, result| result.is_a?(Array) }
          end
          def batch(items)
            items
          end
        end

        contract do
          inputs count: Integer
          returns Integer
          requires { |count| count >= 0 }
          ensures { |count, result| result == count + 1 && result > 0 }
          pure
        end
        def next_count(count)
          count + 1
        end
      end
    RUBY

    results = verifier.source(mixed_source)
    assert_equal 1, results.length
    assert_equal "MixedClassifier#next_count", results.first.name
    assert_equal :proved, results.first.status, results.first.detail

    conflict_source = <<~RUBY
      class Conflict
        extend Trustmark

        contract do
          inputs n: Integer
          returns Integer
          ensures { |n, r| r == n + 1 }
          pure
          runtime_only
        end
        def bump(n)
          n + 1
        end
      end
    RUBY

    conflict_results = verifier.source(conflict_source)
    assert_equal 1, conflict_results.length
    assert_equal :unsupported, conflict_results.first.status
    assert_match(/pure and runtime_only/, conflict_results.first.detail)

    only_runtime_source = <<~RUBY
      class OnlyRuntime
        extend Trustmark

        contract do
          runtime_only
          ensures { |_x, r| r > 0 }
        end
        def positive(x)
          x
        end
      end
    RUBY

    only_runtime_results = verifier.source(only_runtime_source)
    assert_equal 1, only_runtime_results.length
    assert_equal :unsupported, only_runtime_results.first.status
  end

  def test_invariants_do_not_recurse_or_fire_mid_nested_call
    klass = Class.new do
      extend Trustmark

      def initialize
        @a = 1
        @b = 1
      end

      invariant { check { total == @a + @b && @a == @b } }

      contract do
        runtime_only
        ensures { |r| r.is_a?(Integer) }
      end
      def total
        @a + @b
      end

      contract do
        runtime_only
        requires { |delta| delta > 0 }
      end
      def bump_a(delta)
        @a += delta
      end

      contract do
        runtime_only
        requires { |delta| delta > 0 }
        snapshot { total }
        ensures { |delta, _result, before| total == before + (delta * 2) }
      end
      def bump_both(delta)
        bump_a(delta)
        @b += delta
      end
    end

    obj = klass.new
    assert_equal 2, obj.total
    obj.bump_both(3)
    assert_equal 8, obj.total
    assert_raises(Trustmark::InvariantError) { obj.bump_a(1) }
  end

  def test_snapshot_rejects_keyword_postcondition_when_method_parameter_is_named_before
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract do
          runtime_only
          snapshot { :snap }
          ensures { |before:, result:| before == result }
        end
        def f(before:) = before
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract do
          runtime_only
          snapshot { :snap }
          ensures { |x, before:, result:| x == before && result == before }
        end
        def f(x, before:) = before
      end
    end
  end

  def test_invariants_remain_active_across_threads_fibers_and_abandoned_enumerators
    klass = Class.new do
      extend Trustmark

      invariant do
        check { @value >= 0 }
      end

      def initialize
        @value = 0
      end

      contract do
        runtime_only
        ensures { |_delta, _result| true }
      end
      def set(value)
        @value = value
      end

      contract do
        runtime_only
        ensures { |_result| true }
      end
      def stream
        return enum_for(:stream) unless block_given?

        yield @value
        yield @value + 1
      end
    end

    # Prime main thread fiber storage before spawning threads
    primed = klass.new
    primed.set(1)

    objects = Array.new(20) { klass.new }
    threads = Array.new(8) do
      Thread.new do
        50.times do |i|
          objects[i % objects.length].set(i)
        end
      end
    end
    threads.each(&:join)

    objects.each do |obj|
      assert_raises(Trustmark::InvariantError) { obj.set(-1) }
    end

    # Interleaved fibers and abandoned Enumerator#next must not disable invariants
    target = klass.new
    enum = target.stream
    assert_equal 0, enum.next
    assert_raises(Trustmark::InvariantError) { target.set(-1) }

    paused = klass.new
    f1 = Fiber.new do
      paused.set(1)
      Fiber.yield :mid
      paused.set(2)
    end
    assert_equal :mid, f1.resume
    assert_raises(Trustmark::InvariantError) { paused.set(-1) }
  end

  def test_subclass_call_still_enforces_parent_invariant
    parent = Class.new do
      extend Trustmark

      invariant do
        check { @v >= 0 }
      end

      def initialize
        @v = 0
      end

      contract do
        runtime_only
        ensures { |_x, _r| true }
      end
      def set(x)
        @v = x
      end
    end

    child_without_invariant = Class.new(parent) do
      extend Trustmark

      contract do
        runtime_only
        snapshot { @v }
        ensures { |_x, _r, _b| true }
      end
      def set(x)
        super
      end
    end

    child_with_invariant = Class.new(parent) do
      extend Trustmark

      invariant do
        check { @v < 100 }
      end

      contract do
        runtime_only
        snapshot { @v }
        ensures { |_x, _r, _b| true }
      end
      def set(x)
        super
      end
    end

    assert_raises(Trustmark::InvariantError) { child_without_invariant.new.set(-1) }
    assert_raises(Trustmark::InvariantError) { child_with_invariant.new.set(-1) }
    assert_raises(Trustmark::InvariantError) { child_with_invariant.new.set(100) }
    assert_equal 5, child_with_invariant.new.set(5)

    # Plain subclass contracts (no guard or snapshot) must also enforce parent
    # invariants and defer reader checks inside hooks.
    plain_child = Class.new(parent) do
      extend Trustmark

      contract do
        runtime_only
        ensures { |_r| true }
      end
      def v
        @v
      end

      contract do
        runtime_only
        ensures { |_x, _r| true }
      end
      def set(x)
        super(0)
        @v = x
      end

      contract do
        runtime_only
        requires { v < 0 }
        ensures { |r| r == 0 }
      end
      def repair
        @v = 0
      end
    end

    assert_raises(Trustmark::InvariantError) { plain_child.new.set(-1) }
    broken_child = plain_child.new
    broken_child.instance_variable_set(:@v, -5)
    assert_equal 0, broken_child.repair

    # Late parent invariant declared AFTER subclass defines a plain contract
    late_parent = Class.new do
      extend Trustmark

      def initialize
        @v = 0
      end
    end

    late_child = Class.new(late_parent) do
      extend Trustmark

      contract do
        runtime_only
        ensures { |_x, _r| true }
      end
      def set(x)
        @v = x
      end
    end

    late_parent.invariant { check { @v >= 0 } }
    assert_raises(Trustmark::InvariantError) { late_child.new.set(-1) }
    assert_equal 2, late_child.new.set(2)

    # Late include of an invariant-bearing module rewraps existing plain contracts,
    # and frozen or custom-`<` descendants do not break invariant declarations.
    inv_mod = Module.new do
      extend Trustmark
      invariant { check { @v >= 0 } }
    end

    late_includer = Class.new do
      extend Trustmark

      def initialize
        @v = 0
      end

      contract do
        runtime_only
        ensures { |_x, _r| true }
      end
      def set(x)
        @v = x
      end
    end

    late_includer.include(inv_mod)
    assert_raises(Trustmark::InvariantError) { late_includer.new.set(-1) }
    assert_equal 3, late_includer.new.set(3)

    frozen_parent = Class.new do
      extend Trustmark
    end

    frozen_child = Class.new(frozen_parent) do
      extend Trustmark

      contract do
        runtime_only
        ensures { |_x, _r| true }
      end
      def set(x) = x
    end
    frozen_child.freeze

    custom_lt_class = Class.new do
      extend Trustmark

      def self.<(_other)
        raise "custom < must not be invoked by Trustmark"
      end

      contract do
        runtime_only
        ensures { |_x, _r| true }
      end
      def ok(x) = x
    end

    frozen_parent.invariant { check { true } }
    assert_equal 1, custom_lt_class.new.ok(1)
  end

  def test_concern_style_block_only_included_and_prepended_hooks_work_after_extend_trustmark
    concern_style = Module.new do
      def included(base = nil, &block)
        return (@included_blocks ||= []) << block if base.nil? && block

        super
      end

      def prepended(base = nil, &block)
        return (@prepended_blocks ||= []) << block if base.nil? && block

        super
      end

      def extended(base = nil, &block)
        return (@extended_blocks ||= []) << block if base.nil? && block

        super
      end
    end

    mod = Module.new do
      extend concern_style
      extend Trustmark

      included { :included_hook }
      prepended { :prepended_hook }
      extended { :extended_hook }
    end

    assert_equal 1, mod.instance_variable_get(:@included_blocks).length
    assert_equal 1, mod.instance_variable_get(:@prepended_blocks).length
    assert_equal 1, mod.instance_variable_get(:@extended_blocks).length
  end

  def test_live_invariant_lookup_sees_late_extend_and_unmarked_ancestor_changes
    inv_mod = Module.new do
      extend Trustmark

      invariant { check { @v >= 0 } }
    end

    # Case 1: class method with stateful contract (and plain contract) extended
    # with an invariant-bearing module after warming calls.
    klass_with_class_methods = Class.new do
      extend Trustmark

      @v = 0

      class << self
        contract do
          runtime_only
          snapshot { @v }
          ensures { |_x, _r, _b| true }
        end
        def set_stateful(x)
          @v = x
        end

        contract do
          runtime_only
          ensures { |_x, _r| true }
        end
        def set_plain(x)
          @v = x
        end
      end
    end

    assert_equal 1, klass_with_class_methods.set_stateful(1)
    assert_equal 2, klass_with_class_methods.set_plain(2)
    klass_with_class_methods.extend(inv_mod)
    assert_raises(Trustmark::InvariantError) { klass_with_class_methods.set_stateful(-1) }
    assert_raises(Trustmark::InvariantError) { klass_with_class_methods.set_plain(-1) }

    # Case 2: plain unmarked superclass includes a plain unmarked module that
    # already includes an invariant-bearing module, after warming the subclass.
    plain_intermediate = Module.new do
      include inv_mod
    end
    unmarked_super = Class.new do
      def initialize
        @v = 0
      end
    end
    subclass = Class.new(unmarked_super) do
      extend Trustmark

      contract do
        runtime_only
        snapshot { @v }
        ensures { |_x, _r, _b| true }
      end
      def set(x)
        @v = x
      end
    end

    obj = subclass.new
    assert_equal 1, obj.set(1)
    unmarked_super.include(plain_intermediate)
    assert_raises(Trustmark::InvariantError) { obj.set(-1) }

    # Extending a BasicObject with a Trustmark module must not call is_a?
    plain_tm_mod = Module.new do
      extend Trustmark
    end
    basic_obj = BasicObject.new
    Kernel.instance_method(:extend).bind_call(basic_obj, plain_tm_mod)
    Kernel.instance_method(:extend).bind_call(basic_obj, inv_mod)

    # Nearest-ancestor invariant runs before parent invariant when both fail
    order = []
    parent_order = Class.new do
      extend Trustmark
      invariant do
        check do
          order << :parent
          @v >= 0
        end
      end
      def initialize = (@v = 0)
    end
    child_order = Class.new(parent_order) do
      extend Trustmark
      invariant do
        check do
          order << :child
          @v >= 0
        end
      end
      contract do
        runtime_only
        ensures { |_x, _r| true }
      end
      def set(x) = (@v = x)
    end
    assert_raises(Trustmark::InvariantError) { child_order.new.set(-1) }
    assert_equal [:child], order
  end

  def test_cross_fiber_nested_call_checks_invariant_independently
    klass = Class.new do
      extend Trustmark

      invariant do
        check { @v >= 0 }
      end

      def initialize
        @v = 0
      end

      contract do
        runtime_only
        ensures { |_r| true }
      end
      def v
        @v
      end

      contract do
        runtime_only
        ensures { |_r| true }
      end
      def fiber_work
        @v = -1
        seen = Enumerator.new { |y| y << v }.next
        @v = 0
        seen
      end
    end

    assert_raises(Trustmark::InvariantError) { klass.new.fiber_work }
  end

  def test_contracted_reader_inside_guard_requires_or_snapshot_does_not_fire_invariant_prematurely
    klass = Class.new do
      extend Trustmark

      invariant do
        check { @v >= 0 }
      end

      def initialize(v)
        @v = v
      end

      contract do
        runtime_only
        ensures { |_r| true }
      end
      def v
        @v
      end

      contract do
        runtime_only
        guard { v < 0 }
        requires { v < 0 }
        snapshot { v }
        ensures { |result, before| before < 0 && result == 0 }
      end
      def repair
        @v = 0
      end

      contract do
        runtime_only
        guard { v > 0 }
        ensures { |_r| true }
      end
      def guarded_noop
        :skipped
      end
    end

    broken = klass.new(-5)
    assert_equal :skipped, broken.guarded_noop
    assert_equal 0, broken.repair
    assert_equal 0, broken.v
  end

  def test_stateful_contracts_support_basic_object_and_overridden_object_id
    basic = Class.new(BasicObject) do
      extend ::Trustmark

      invariant do
        check { @v >= 0 }
      end

      def initialize
        @v = 0
      end

      contract do
        runtime_only
        snapshot { @v }
        ensures { |delta, result, before| result == before + delta }
      end
      def add(delta)
        @v += delta
      end
    end

    obj = basic.new
    assert_equal 3, obj.add(3)
    assert_raises(Trustmark::InvariantError) { obj.add(-10) }

    object_id_calls = 0
    custom_id = Class.new do
      extend Trustmark

      invariant do
        check { @v >= 0 }
      end

      def initialize
        @v = 0
      end

      old_verbose = $VERBOSE
      $VERBOSE = nil
      begin
        define_method(:object_id) do
          object_id_calls += 1
          42
        end
      ensure
        $VERBOSE = old_verbose
      end

      contract do
        runtime_only
        snapshot { @v }
        ensures { |delta, result, before| result == before + delta }
      end
      def add(delta)
        @v += delta
      end
    end

    custom = custom_id.new
    assert_equal 5, custom.add(5)
    assert_equal 0, object_id_calls
    assert_raises(Trustmark::InvariantError) { custom.add(-10) }
    assert_equal 0, object_id_calls
  end

  def test_verifier_rejects_dangling_runtime_only_contracts
    source = <<~RUBY
      class Dangling
        extend Trustmark

        contract do
          runtime_only
        end

        contract do
          inputs x: Integer
          returns Integer
          ensures { |x, result| result == x }
          pure
        end
        def id(x)
          x
        end

        class << self
          contract do
            runtime_only
          end
        end
      end
    RUBY

    results = Trustmark::Verifier::Check.new.source(source)
    unsupported = results.select { |r| r.status == :unsupported }
    assert_equal 2, unsupported.length
    assert unsupported.all? { |r| r.detail.include?("must immediately precede a method") }
  end

  def test_late_invariant_skips_removed_methods_and_does_not_double_wrap_prepended_methods
    removed = Class.new do
      extend Trustmark
      contract do
        runtime_only
        ensures { |_r| true }
      end
      def a = :a

      contract do
        runtime_only
        ensures { |_r| true }
      end
      def b = :b

      remove_method :a
      undef_method :b
      invariant { check { true } }
    end

    assert_raises(NoMethodError) { removed.new.a }
    assert_raises(NoMethodError) { removed.new.b }

    calls = 0
    wrapper_mod = Module.new do
      def work(x)
        super
      end
    end

    prepended_class = Class.new do
      extend Trustmark
      contract do
        runtime_only
        requires do |x|
          calls += 1
          x > 0
        end
      end
      def work(x) = x * 2

      prepend wrapper_mod
      invariant { check { true } }
    end

    assert_equal 10, prepended_class.new.work(5)
    assert_equal 1, calls
  end
end
