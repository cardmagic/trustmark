# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "rbconfig"
require "tempfile"
require_relative "../lib/trustmark/verifier"

class ScopeTest < Minitest::Test
  LIB = File.expand_path("../lib", __dir__)

  def test_scope_returns_cached_module_and_validates_symbol
    mod1 = Trustmark.scope(:billing)
    mod2 = Trustmark.scope(:billing)

    assert_same mod1, mod2
    assert_instance_of Module, mod1
    assert_equal :billing, mod1.trustmark_scope_name
    assert_equal "Trustmark.scope(:billing)", mod1.inspect

    assert_raises(ArgumentError) { Trustmark.scope("billing") }
    assert_raises(ArgumentError) { Trustmark.scope(nil) }
    assert_raises(ArgumentError) { Trustmark.enable!("billing") }
    assert_raises(ArgumentError) { Trustmark.enabled?(123) }
  end

  def test_global_trustmark_does_not_enable_inert_library_scope
    script = <<~RUBY
      require "trustmark"

      class AppModel
        extend Trustmark
        contract { requires { |n| n > 0 } }
        def keep(n) = n
      end

      class LibModel
        extend Trustmark.scope(:classifier)
        contract { requires { |n| n > 0 } }
        def keep(n) = n

        class << self
          contract { requires { |n| n > 0 } }
          def keep_class(n) = n
        end
      end

      abort "global should be enabled" unless Trustmark.enabled?
      abort "scope should default disabled" if Trustmark.enabled?(:classifier)
      abort "app model should be enabled" unless AppModel.trustmark_enabled?
      abort "lib model should be disabled" if LibModel.trustmark_enabled?
      abort "lib singleton should be disabled" if LibModel.singleton_class.trustmark_enabled?
      abort "lib method should not be wrapped" if LibModel.instance_method(:keep).source_location.first.include?("trustmark/runtime.rb")
      abort "lib inert call failed" unless LibModel.new.keep(-5) == -5
      abort "lib class inert call failed" unless LibModel.keep_class(-5) == -5

      begin
        AppModel.new.keep(-1)
        abort "app precondition did not fire"
      rescue Trustmark::PreconditionError
        nil
      end
    RUBY

    Tempfile.create(["trustmark_scope_sorbet", ".rb"]) do |file|
      file.write(script)
      file.flush
      output, status = Open3.capture2e(RbConfig.ruby, "-I", LIB, file.path)
      assert status.success?, "subprocess failed:\n#{output}"
    end
  end

  def test_enabling_library_scope_does_not_enable_global_or_other_scopes
    script = <<~RUBY
      require "trustmark-runtime"
      Trustmark.enable!(:classifier)

      class GlobalModel
        extend Trustmark
        contract { requires { |n| n > 0 } }
        def keep(n) = n
      end

      class OtherLibModel
        extend Trustmark.scope(:other_lib)
        contract { requires { |n| n > 0 } }
        def keep(n) = n
      end

      class ClassifierModel
        extend Trustmark.scope(:classifier)
        contract { requires { |n| n > 0 } }
        def keep(n) = n

        class << self
          contract { requires { |n| n > 0 } }
          def keep_class(n) = n
        end
      end

      abort "global should remain disabled" if Trustmark.enabled?
      abort "other scope should remain disabled" if Trustmark.enabled?(:other_lib)
      abort "classifier scope should be enabled" unless Trustmark.enabled?(:classifier)
      abort "global model should be inert" unless GlobalModel.new.keep(-1) == -1
      abort "other lib model should be inert" unless OtherLibModel.new.keep(-1) == -1
      abort "classifier model should be enabled" unless ClassifierModel.trustmark_enabled?
      abort "classifier singleton should be enabled" unless ClassifierModel.singleton_class.trustmark_enabled?

      begin
        ClassifierModel.new.keep(-1)
        abort "classifier instance precondition did not fire"
      rescue Trustmark::PreconditionError
        nil
      end

      begin
        ClassifierModel.keep_class(-1)
        abort "classifier class precondition did not fire"
      rescue Trustmark::PreconditionError
        nil
      end

      # Disabling :classifier affects only future extensions of :classifier, not global require "trustmark".
      Trustmark.send(:disable!, :classifier)
      abort "classifier scope should now be disabled" if Trustmark.enabled?(:classifier)
      require "trustmark"
      abort "global require trustmark should still enable global mode" unless Trustmark.enabled?

      class LaterClassifierModel
        extend Trustmark.scope(:classifier)
        contract { requires { |n| n > 0 } }
        def keep(n) = n
      end
      abort "later classifier model should be disabled" if LaterClassifierModel.trustmark_enabled?
      abort "later classifier call should be inert" unless LaterClassifierModel.new.keep(-1) == -1
    RUBY

    Tempfile.create(["trustmark_scope_sorbet", ".rb"]) do |file|
      file.write(script)
      file.flush
      output, status = Open3.capture2e(RbConfig.ruby, "-I", LIB, file.path)
      assert status.success?, "subprocess failed:\n#{output}"
    end
  end

  def test_scoped_runtime_coexists_with_sorbet_sig_in_both_extend_orders
    script = <<~RUBY
      require "sorbet-runtime"
      require "trustmark-runtime"
      Trustmark.enable!(:sorbet_scope)

      [true, false].each do |scope_first|
        klass = Class.new do
          extend(scope_first ? Trustmark.scope(:sorbet_scope) : T::Sig)
          extend(scope_first ? T::Sig : Trustmark.scope(:sorbet_scope))

          contract do
            requires { |n| n > 0 }
            ensures { |n, r| r == n + 1 }
          end
          sig { params(n: Integer).returns(Integer) }
          def bump(n)
            n + 1
          end
        end

        abort "bump failed" unless klass.new.bump(2) == 3
        begin
          klass.new.bump(0)
          abort "precondition did not fire"
        rescue Trustmark::PreconditionError
          nil
        end
        begin
          klass.new.bump("bad")
          abort "sorbet type error did not fire"
        rescue TypeError
          nil
        end
      end
    RUBY

    Tempfile.create(["trustmark_scope_sorbet", ".rb"]) do |file|
      file.write(script)
      file.flush
      output, status = Open3.capture2e(RbConfig.ruby, "-I", LIB, file.path)
      assert status.success?, "subprocess failed:\n#{output}"
    end
  end

  def test_verifier_accepts_literal_scope_extension_and_rejects_dynamic_scope
    verifier = Trustmark::Verifier::Check.new
    valid_source = <<~RUBY
      class ScopedMath
        extend Trustmark.scope(:classifier)

        contract do
          inputs n: Integer
          returns Integer
          requires { |n| n >= 0 }
          ensures { |n, r| r == n + 1 && r > 0 }
          pure
        end
        def bump(n)
          n + 1
        end
      end
    RUBY

    results = verifier.source(valid_source)
    assert_equal 1, results.length
    assert_equal :proved, results.first.status, results.first.detail
    assert_equal "ScopedMath#bump", results.first.name

    dynamic_source = <<~RUBY
      class DynamicScopeMath
        NAME = :classifier
        extend Trustmark.scope(NAME)

        contract do
          inputs n: Integer
          returns Integer
          ensures { |n, r| r == n + 1 }
          pure
        end
        def bump(n)
          n + 1
        end
      end
    RUBY

    dynamic_results = verifier.source(dynamic_source)
    assert_equal 1, dynamic_results.length
    assert_equal :unsupported, dynamic_results.first.status
  end

  def test_subclass_extending_t_sig_keeps_inherited_scope_enabled
    script = <<~RUBY
      require "sorbet-runtime"
      require "trustmark-runtime"
      Trustmark.enable!(:lib)

      class ParentModel
        extend Trustmark.scope(:lib)
      end

      class ChildModel < ParentModel
        extend T::Sig

        contract { requires { |x| x > 0 } }
        def f(x) = x

        contract do
          requires { |x| x > 0 }
          ensures { |x, r| r == x + 1 }
        end
        sig { params(x: Integer).returns(Integer) }
        def g(x) = x + 1
      end

      abort "child should stay enabled" unless ChildModel.trustmark_enabled?
      abort "g failed" unless ChildModel.new.g(2) == 3
      begin
        ChildModel.new.f(-1)
        abort "f precondition did not fire"
      rescue Trustmark::PreconditionError
        nil
      end
      begin
        ChildModel.new.g(-1)
        abort "g precondition did not fire"
      rescue Trustmark::PreconditionError
        nil
      end
    RUBY

    assert_subprocess_succeeds(script)
  end

  def test_three_level_mixed_scope_hierarchy_honors_each_class_mode
    script = <<~RUBY
      require "trustmark-runtime"
      Trustmark.enable!(:on)

      class OnParent
        extend Trustmark.scope(:on)
      end

      class OffChild < OnParent
        extend Trustmark.scope(:off)
      end

      class OnGrandchild < OffChild
        extend Trustmark.scope(:on)
        contract { requires { |x| x > 0 } }
        def f(x) = x
      end

      abort "OnGrandchild should be enabled" unless OnGrandchild.trustmark_enabled?
      begin
        OnGrandchild.new.f(-1)
        abort "OnGrandchild precondition did not fire"
      rescue Trustmark::PreconditionError
        nil
      end

      class OffParent
        extend Trustmark.scope(:off)
      end

      class OnChild < OffParent
        extend Trustmark.scope(:on)
      end

      class OffGrandchild < OnChild
        extend Trustmark.scope(:off)
        contract { requires { |x| x > 0 } }
        def f(x) = x
      end

      abort "OffGrandchild should be disabled" if OffGrandchild.trustmark_enabled?
      abort "OffGrandchild should be inert" unless OffGrandchild.new.f(-1) == -1
    RUBY

    assert_subprocess_succeeds(script)
  end

  private

  def assert_subprocess_succeeds(script)
    Tempfile.create(["trustmark_scope", ".rb"]) do |file|
      file.write(script)
      file.flush
      output, status = Open3.capture2e(RbConfig.ruby, "-I", LIB, file.path)
      assert status.success?, "subprocess failed:\n#{output}"
    end
  end
end
