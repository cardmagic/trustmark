require "minitest/autorun"
require_relative "tracepoint_helper"
require "trustmark"
require_relative "../examples/counts"
require_relative "../examples/best_label"

class RuntimeTest < Minitest::Test
  def test_counts
    model = TrainingCounts.new
    assert_equal 7, model.train(3, 4)
    assert_equal 0, model.untrain(3, 3)
    assert_equal 10**100 + 7, model.train(10**100, 7)
  end

  def test_precondition_rejects_before_body
    assert_raises(Trustmark::PreconditionError) { TrainingCounts.new.train(-1, 1) }
    assert_raises(Trustmark::PreconditionError) { TrainingCounts.new.untrain(1, 2) }
  end

  def test_type_validation
    assert_raises(Trustmark::PreconditionError) { TrainingCounts.new.train(1, "2") }
  end

  def test_argument_count
    assert_raises(ArgumentError) { TrainingCounts.new.train(1) }
    assert_raises(ArgumentError) { TrainingCounts.new.train(count: 1, amount: 2) }
  end

  def test_best_label
    assert_equal "ham", BestLabel.new.best_label({"spam" => -4.0, "ham" => -2.0})
    assert_equal "first", BestLabel.new.best_label({"first" => 2.0, "second" => 2.0})
    assert_raises(Trustmark::PreconditionError) { BestLabel.new.best_label({}) }
    assert_raises(Trustmark::PreconditionError) { BestLabel.new.best_label({"spam" => Float::NAN}) }
  end

  def test_postcondition_after_early_return
    klass = Class.new do
      extend Trustmark
      contract do
        ensures { |x, result| result >= x }
      end
      def increase(x)
        return x - 1 if x < 4
        x + 1
      end
    end
    assert_equal 5, klass.new.increase(4)
    assert_raises(Trustmark::PostconditionError) { klass.new.increase(3) }
  end

  def test_return_type_failure
    klass = Class.new do
      extend Trustmark
      contract do
        returns Integer
      end
      def answer
        "42"
      end
    end
    assert_raises(Trustmark::PostconditionError) { klass.new.answer }
  end

  def test_blocks_forward_and_method_exception_preserved
    klass = Class.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x * 2 }
      end
      def twice(x)
        yield(x)
      end
    end
    assert_equal 6, klass.new.twice(3) { |x| x * 2 }
    assert_raises(RuntimeError) { klass.new.twice(3) { raise "boom" } }
  end

  def test_private_visibility
    klass = Class.new do
      extend Trustmark
      private
      contract do
        ensures { |x, result| result == x }
      end
      def hidden(x)
        x
      end
    end
    assert klass.private_method_defined?(:hidden)
    assert_raises(NoMethodError) { klass.new.hidden(1) }
    assert_equal 1, klass.new.send(:hidden, 1)
  end

  def test_redefinition_retains_contract
    klass = Class.new do
      extend Trustmark
      contract do
        ensures { |x, result| result >= x }
      end
      def increase(x) = x + 1
      def increase(x) = x - 1
    end
    assert_raises(Trustmark::PostconditionError) { klass.new.increase(1) }
  end

  def test_invalid_declaration_fails_closed
    klass = Class.new { extend Trustmark }
    assert_raises(Trustmark::DeclarationError) do
      klass.class_eval do
        contract do
          requires { |x| x > 0 }
        end
        def bad(x, y) = x + y
      end
    end
    assert_raises(Trustmark::DeclarationError) { klass.new.bad(1, 2) }
  end

  def test_singleton_declaration_fails_without_poisoning_next_method
    klass = Class.new { extend Trustmark }
    assert_raises(Trustmark::DeclarationError) do
      klass.class_eval do
        contract do
          ensures { |result| result == 1 }
        end
        def self.bad = 0
      end
    end
    assert_raises(Trustmark::DeclarationError) { klass.bad }
    klass.class_eval { def normal = 2 }
    assert_equal 2, klass.new.normal
    assert_empty klass.trustmark_contracts
  end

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
    assert_equal 5, child.new.calculate(4)
  end

  def test_ordinary_methods_unaffected
    klass = Class.new do
      extend Trustmark
      def normal(a: 2) = a
    end
    assert_equal 7, klass.new.normal(a: 7)
  end

  def test_purity_is_metadata_not_runtime_sandbox
    assert TrainingCounts.trustmark_contracts.fetch(:train).pure?
    refute BestLabel.trustmark_contracts.fetch(:best_label).pure?
  end

  def test_multiple_preconditions_and_postconditions
    klass = Class.new do
      extend Trustmark
      contract do
        requires { |x| x > 0 }
        requires { |x| x < 10 }
        ensures { |x, result| result > x }
        ensures { |x, result| result < 20 }
      end
      def inc(x) = x + 1
    end
    assert_equal 6, klass.new.inc(5)
    assert_raises(Trustmark::PreconditionError) { klass.new.inc(11) }
  end
end
