# frozen_string_literal: true
require_relative "tracepoint_helper"
require "minitest/autorun"
require "trustmark"
require "sorbet-runtime"

class SorbetCoexistenceTest < Minitest::Test
  def build_class(trustmark_first:, sig_before_contract:, checked: :always)
    Class.new do
      if trustmark_first
        extend Trustmark
        extend T::Sig
      else
        extend T::Sig
        extend Trustmark
      end

      declare = lambda do
        contract do
          requires { |x| x >= 0 }
          ensures { |x, result| result == x + 1 }
        end
      end
      signature = lambda do
        sig { params(x: Integer).returns(Integer).checked(checked) }
      end

      if sig_before_contract
        signature.call
        declare.call
      else
        declare.call
        signature.call
      end

      def increment(x)
        x + 1
      end
    end
  end

  def each_declaration_order
    [true, false].product([true, false]).each do |trustmark_first, sig_before_contract|
      yield trustmark_first, sig_before_contract
    end
  end

  def test_sig_and_contract_load_in_either_order
    each_declaration_order do |trustmark_first, sig_before_contract|
      klass = build_class(trustmark_first: trustmark_first, sig_before_contract: sig_before_contract)
      assert_equal 3, klass.new.increment(2)
    end
  end

  def test_sorbet_type_violation_still_raises_sorbet_error
    each_declaration_order do |trustmark_first, sig_before_contract|
      klass = build_class(trustmark_first: trustmark_first, sig_before_contract: sig_before_contract)
      error = assert_raises(TypeError) { klass.new.increment("2") }
      assert_match(/Integer/, error.message)
    end
  end

  def test_contract_violation_still_raises_trustmark_error
    each_declaration_order do |trustmark_first, sig_before_contract|
      klass = build_class(trustmark_first: trustmark_first, sig_before_contract: sig_before_contract)
      assert_raises(Trustmark::PreconditionError) { klass.new.increment(-1) }
    end
  end

  def test_postcondition_violation_still_raises_trustmark_error
    klass = Class.new do
      extend T::Sig
      extend Trustmark
      contract do
        ensures { |x, result| result == x + 1 }
      end
      sig { params(x: Integer).returns(Integer) }
      def increment(x)
        x - 1
      end
    end
    assert_raises(Trustmark::PostconditionError) { klass.new.increment(2) }
  end

  def test_coexistence_with_runtime_checks_disabled
    each_declaration_order do |trustmark_first, sig_before_contract|
      klass = build_class(
        trustmark_first: trustmark_first,
        sig_before_contract: sig_before_contract,
        checked: :never
      )
      assert_equal 3, klass.new.increment(2)
      assert_raises(Trustmark::PreconditionError) { klass.new.increment(-1) }
    end
  end

  def test_rejected_shapes_do_not_leave_a_pending_sorbet_signature
    [true, false].product([:keyword, :singleton]).each do |trustmark_first, shape|
      klass = Class.new do
        if trustmark_first
          extend Trustmark
          extend T::Sig
        else
          extend T::Sig
          extend Trustmark
        end
      end
      error = assert_raises(Trustmark::DeclarationError) do
        klass.class_eval do
          contract do
            ensures { |result| result == 1 }
          end
          if shape == :keyword
            sig { params(x: Integer).returns(Integer) }
            def label(x:) = x
          else
            sig { returns(Integer) }
            def self.answer = 1
          end
        end
      end
      assert_match(/required positional|singleton/, error.message)
      klass.class_eval { def later(x) = x }
      assert_nil T::Utils.signature_for_instance_method(klass, :later)
      assert_equal "x", klass.new.later("x")
    end
  end

  def test_core_runtime_does_not_require_sorbet
    runtime_dependencies = Gem.loaded_specs.fetch("trustmark").dependencies.select(&:runtime?)
    refute_includes runtime_dependencies.map(&:name), "sorbet-runtime"
  end
end
