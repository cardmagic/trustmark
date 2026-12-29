# frozen_string_literal: true
require_relative "tracepoint_helper"
require "minitest/autorun"
require "trustmark"
require "sorbet-runtime"
require "tmpdir"
require "fileutils"
require "weakref"
require "open3"
require "rbconfig"

class ReviewRuntimeTest < Minitest::Test
  def test_contracted_super_does_not_recurse
    parent = Class.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      def calculate(x) = x
    end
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

  def test_object_extending_contracted_module
    mod = Module.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      def ident(x) = x
    end
    object = Object.new
    object.extend(mod)
    assert_equal 3, object.ident(3)
  end

  def test_caller_block_identity_and_keyword_forwarding
    klass = Class.new do
      extend Trustmark
      contract do
        ensures { |result| true }
      end
      def defaults
        yield
      end

      def keywords
        yield(k: 1)
      end

      def configure(&blk)
        instance_eval(&blk)
      end

      def capture(&blk)
        blk
      end
    end
    block = proc { |a = 1, b = 2| [a, b] }
    assert_equal [1, 2], klass.new.defaults(&block)
    seen = nil
    klass.new.keywords { |k:| seen = k }
    assert_equal 1, seen

    original = proc { |a = 1, b = 2| [a, b] }
    assert_equal 0, original.arity
    captured = klass.new.capture(&original)
    assert_same original, captured
    assert_equal 0, captured.arity
    assert_equal [1, 2], klass.new.defaults(&original)

    dsl = klass.new.configure(&proc { :dsl })
    assert_equal :dsl, dsl
    receiver = nil
    klass.new.configure(&proc { receiver = self })
    assert_instance_of klass, receiver
  end

  def test_repeated_underscore_parameters_keep_both_arguments
    klass = Class.new do
      extend Trustmark
      contract do
        ensures { |a, b, result| a == 1 && b == 2 && result == 0 }
      end
      def pair(_a, _a)
        0
      end
    end
    assert_equal 0, klass.new.pair(1, 2)
  end

  def test_signed_redefinition_runs_the_new_method_in_both_extend_orders
    [true, false].each do |trustmark_first|
      klass = Class.new do
        if trustmark_first
          extend Trustmark
          extend T::Sig
        else
          extend T::Sig
          extend Trustmark
        end
        contract do
          ensures { |x, result| result >= x }
        end
        sig { params(x: Integer).returns(Integer) }
        def increase(x) = x + 1
      end
      klass.class_eval do
        sig { params(x: Integer).returns(Integer) }
        def increase(x) = x - 1
      end
      assert_raises(Trustmark::PostconditionError) { klass.new.increase(1) }
      assert_raises(TypeError) { klass.new.increase("1") }
    end
  end

  def test_unsigned_contracted_method_can_be_redefined_with_a_sig
    [true, false].each do |trustmark_first|
      klass = Class.new do
        if trustmark_first
          extend Trustmark
          extend T::Sig
        else
          extend T::Sig
          extend Trustmark
        end
        contract do
          ensures { |x, result| result >= x }
        end
        def increase(x) = x + 1
      end
      klass.class_eval do
        sig { params(x: Integer).returns(Integer) }
        def increase(x) = x - 1
      end
      assert_raises(Trustmark::PostconditionError) { klass.new.increase(1) }
      assert_raises(TypeError) { klass.new.increase("1") }
    end
  end

  def test_alias_then_redefinition_does_not_recurse
    klass = Class.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      def ident(x) = x
      alias_method :copy, :ident
      def ident(x)
        copy(x)
      end
    end
    assert_equal 4, klass.new.ident(4)
    assert_equal 4, klass.new.copy(4)
  end

  def test_block_and_blk_parameter_names_do_not_hang
    klass = Class.new do
      extend Trustmark
      contract do
        ensures { |block, blk, result| result == [block, blk] }
      end
      def both(block, blk) = [block, blk]
    end
    assert_equal [1, 2], klass.new.both(1, 2)
  end

  def test_wrapper_does_not_shadow_user_parameter_names
    %w[definition implementation name block result args].each do |parameter|
      klass = Class.new
      klass.extend(Trustmark)
      klass.class_eval do
        contract do
          ensures { |value, out| out == value }
        end
        define_method(:ident) { |value| value }
      end
      path = File.join(Dir.mktmpdir("trustmark"), "trustmark_param_#{parameter}.rb")
      File.write(path, <<~RUBY)
        klass = $trustmark_param_class
        klass.class_eval do
          contract do
            ensures { |#{parameter}, out| out == #{parameter} }
          end
          def ident(#{parameter})
            #{parameter}
          end
        end
      RUBY
      $trustmark_param_class = klass
      load path
      FileUtils.remove_entry(File.dirname(path))
      assert_equal 4, klass.new.ident(4), parameter
    end

    shadowed = Class.new do
      extend Trustmark
      contract do
        ensures { |result, out| out == result }
      end
      def ident(result) = result + 1
    end
    assert_raises(Trustmark::PostconditionError) { shadowed.new.ident(3) }
  end

  def test_redefinition_under_sig_retains_contract_when_trustmark_is_extended_first
    klass = Class.new do
      extend Trustmark
      extend T::Sig
      contract do
        ensures { |x, result| result >= x }
      end
      sig { params(x: Integer).returns(Integer) }
      def increase(x) = x + 1
    end
    klass.class_eval do
      sig { params(x: Integer).returns(Integer) }
      def increase(x) = x - 1
    end
    assert_raises(Trustmark::PostconditionError) { klass.new.increase(1) }
  end

  def test_private_contract_and_hook_order
    klass = Class.new do
      extend T::Sig
      extend Trustmark
      private
      contract do
        ensures { |x, result| result == x }
      end
      sig { params(x: Integer).returns(Integer) }
      def hidden(x) = x
    end
    assert klass.private_method_defined?(:hidden)
    assert_equal 4, klass.new.send(:hidden, 4)
    assert_raises(TypeError) { klass.new.send(:hidden, "4") }
  end

  def test_abstract_sig_does_not_drop_the_contract_wrapper
    error = assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |result| result == 1 }
        end
        sig { abstract.returns(Integer) }
        def missing; end
      end
    end
    assert_equal "Trustmark supports only a plain params/returns Sorbet sig", error.message
  end

  def test_leftover_sig_from_another_class_does_not_attach
    first = Class.new do
      extend T::Sig
      sig { returns(String) }
      def answer = "first"
    end
    second = Class.new do
      extend T::Sig
      extend Trustmark
      contract do
        ensures { |result| result == 1 }
      end
      def answer = 1
    end
    assert_equal "first", first.new.answer
    assert_equal 1, second.new.answer
    assert_nil T::Utils.signature_for_instance_method(second, :answer)
  end

  def test_class_eval_abstract_sig_is_rejected_at_load
    klass = Class.new do
      extend Trustmark
      extend T::Sig
    end
    error = assert_raises(Trustmark::DeclarationError) do
      klass.class_eval do
        contract do
          ensures { |result| true }
        end
        sig { abstract.returns(Integer) }
        def missing; end
      end
    end
    assert_equal "Trustmark supports only a plain params/returns Sorbet sig", error.message
  end

  def test_signed_alias_then_redefinition_keeps_the_original_implementation
    [true, false].each do |trustmark_first|
      path = File.join(Dir.mktmpdir("trustmark"), "trustmark_signed_alias_#{trustmark_first}.rb")
      File.write(path, <<~RUBY)
        class SignedAlias#{trustmark_first ? "A" : "B"}
          extend #{trustmark_first ? "Trustmark" : "T::Sig"}
          extend #{trustmark_first ? "T::Sig" : "Trustmark"}
          contract do
            ensures { |x, result| result >= x }
          end
          sig { params(x: Integer).returns(Integer) }
          def ident(x) = x + 10
          alias_method :copy, :ident
          def ident(x) = copy(x) + 1
        end
      RUBY
      load path
      klass = Object.const_get("SignedAlias#{trustmark_first ? "A" : "B"}")
      assert_equal 12, klass.new.ident(1)
      assert_equal 11, klass.new.copy(1)
    ensure
      FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
    end
  end

  def test_signed_reopen_rebinds_before_and_after_the_first_call
    [true, false].each do |trustmark_first|
      [false, true].each do |call_first|
        path = File.join(Dir.mktmpdir("trustmark"), "trustmark_reopen_#{trustmark_first}_#{call_first}.rb")
        name = "SignedReopen#{trustmark_first ? "T" : "S"}#{call_first ? "A" : "B"}"
        first = trustmark_first ? "Trustmark" : "T::Sig"
        second = trustmark_first ? "T::Sig" : "Trustmark"
        File.write(path, <<~RUBY)
          class #{name}
            extend #{first}
            extend #{second}
            contract do
              ensures { |x, result| result == x }
            end
            sig { params(x: Integer).returns(Integer) }
            def ident(x) = x
          end
        RUBY
        load path
        klass = Object.const_get(name)
        klass.new.ident(1) if call_first
        File.write(path, <<~RUBY)
          class #{name}
            contract do
              ensures { |x, result| result == x + 1 }
            end
            sig { params(x: Integer).returns(Integer) }
            def ident(x) = x + 1
          end
        RUBY
        load path
        assert_equal 3, klass.new.ident(2)
      ensure
        FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
      end
    end
  end

  def test_concurrent_first_call_runs_the_contract
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_concurrent_sig.rb")
    File.write(path, <<~RUBY)
      class ConcurrentSigned
        extend Trustmark
        extend T::Sig
        contract do
          requires { |x| x >= 0 }
          ensures { |x, result| result == x }
        end
        sig { params(x: Integer).returns(Integer) }
        def ident(x) = x
      end
    RUBY
    load path
    results = 8.times.map do
      Thread.new { ConcurrentSigned.new.ident(1) }
    end.map(&:value)
    assert_equal [1] * 8, results
    assert_raises(Trustmark::PreconditionError) { ConcurrentSigned.new.ident(-1) }
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_abstract_after_returns_and_abstract_colon_are_rejected_at_load
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_abstract_forms.rb")
    File.write(path, <<~RUBY)
      class AbstractForms
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |x, result| result == x }
        end
        sig do
          params(x: Integer).returns(Integer)
          abstract
        end
        def ident(x); end
      end
    RUBY
    error = assert_raises(Trustmark::DeclarationError) { load path }
    assert_equal "Trustmark supports only a plain params/returns Sorbet sig", error.message

    File.write(path, <<~RUBY)
      class AbstractColonForm
        extend Trustmark
        extend T::Sig
        extend T::DefMods
        contract do
          ensures { |x, result| result == x }
        end
        sig { params(x: Integer).returns(Integer) }
        def ident(x) = x
        abstract :ident
      end
    RUBY
    error = assert_raises(Trustmark::DeclarationError) { load path }
    assert_equal "Trustmark supports only a plain params/returns Sorbet sig", error.message
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_visibility_follows_private_protected_and_public
    klass = Class.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      def hidden(x) = x
      private :hidden
      contract do
        ensures { |x, result| result == x }
      end
      protected def guarded(x) = x
    end
    assert_equal 1, klass.new.send(:hidden, 1)
    assert klass.private_method_defined?(:hidden)
    assert_raises(NoMethodError) { klass.new.hidden(1) }
    assert_equal 1, klass.new.send(:guarded, 1)
    assert klass.protected_method_defined?(:guarded)
    klass.send(:public, :hidden)
    assert_equal 2, klass.new.send(:hidden, 2)
    assert klass.public_method_defined?(:hidden)
    assert_equal 2, klass.new.hidden(2)
  end

  def test_user_class_method_survives_extend
    klass = Class.new do
      def self.build_wrapper = :kept
    end
    klass.extend(Trustmark)
    assert_equal :kept, klass.build_wrapper
  end

  def test_nilable_and_array_sigs_are_accepted_at_runtime
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_rich_sig.rb")
    File.write(path, <<~RUBY)
      require "trustmark"
      require "sorbet-runtime"
      class RichSig
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |x, result| result == x }
        end
        sig { params(x: T.nilable(Integer)).returns(T.nilable(Integer)) }
        def maybe(x) = x
        contract do
          ensures { |x, result| result == x }
        end
        sig { params(x: T::Array[Integer]).returns(T::Array[Integer]) }
        def list(x) = x
      end
    RUBY
    load path
    assert_nil RichSig.new.maybe(nil)
    assert_equal [1], RichSig.new.list([1])
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_visibility_is_immediate_for_private_and_protected
    klass = Class.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      private def hidden(x) = x
      contract do
        ensures { |x, result| result == x }
      end
      def named(x) = x
      private :named
      contract do
        ensures { |x, result| result == x }
      end
      protected def guarded(x) = x
    end
    assert klass.private_method_defined?(:hidden)
    assert klass.private_method_defined?(:named)
    assert klass.protected_method_defined?(:guarded)
    assert_raises(NoMethodError) { klass.new.hidden(1) }
    assert_raises(NoMethodError) { klass.new.named(1) }
  end

  def test_failed_signed_call_retries_after_the_constant_exists
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_retry_sig.rb")
    File.write(path, <<~RUBY)
      class RetrySigned
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |result| result.is_a?(RetryLater) }
        end
        sig { returns(RetryLater) }
        def build = RetryLater.new
        contract do
          ensures { |x, result| result == x }
        end
        def ident(x) = x
      end
    RUBY
    load path
    assert_raises(NameError) { RetrySigned.new.build }
    Object.const_set(:RetryLater, Class.new)
    assert_instance_of RetryLater, RetrySigned.new.build
    assert_equal 1, RetrySigned.new.ident(1)
  ensure
    Object.send(:remove_const, :RetryLater) if Object.const_defined?(:RetryLater)
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_module_function_contracts_in_both_orders
    first = Module.new do
      extend Trustmark
      module_function
      contract do
        requires { |x| x > 0 }
      end
      def ident(x) = x
    end
    assert_raises(Trustmark::PreconditionError) { first.ident(-1) }

    second = Module.new do
      extend Trustmark
      contract do
        requires { |x| x > 0 }
      end
      def ident(x) = x
      module_function :ident
    end
    assert_equal 2, second.ident(2)
    assert_raises(Trustmark::PreconditionError) { second.ident(-1) }
  end

  def test_eval_string_contracts_still_run
    klass = Class.new { extend Trustmark }
    klass.class_eval("contract do\n  requires { |x| x > 0 }\nend\ndef ident(x) = x\n")
    assert_raises(Trustmark::PreconditionError) { klass.new.ident(-1) }
    klass.module_eval("contract do\n  requires { |x| x > 0 }\nend\ndef other(x) = x\n")
    assert_raises(Trustmark::PreconditionError) { klass.new.other(-1) }
  end

  def test_alias_of_inherited_private_method_stays_private
    parent = Class.new do
      extend Trustmark
      private
      def secret(x) = x
    end
    child = Class.new(parent) { alias_method :copy, :secret }
    assert child.private_method_defined?(:copy)
  end

  def test_pending_contract_is_not_consumed_by_an_alias
    klass = Class.new do
      extend Trustmark
      def original(x) = x
      contract do
        ensures { |x, result| result == x + 1 }
      end
      alias_method :copy, :original
      def later(x) = x
    end
    assert_raises(Trustmark::PostconditionError) { klass.new.copy(1) }
    assert_equal 1, klass.new.later(1)
  end

  def test_run_all_sig_blocks_before_the_first_call
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_run_all.rb")
    File.write(path, <<~RUBY)
      class RunAllSigs
        extend Trustmark
        extend T::Sig
        contract do
          requires { |x| x >= 0 }
        end
        sig { params(x: Integer).returns(Integer) }
        def ident(x) = x
      end
    RUBY
    load path
    T::Utils.run_all_sig_blocks
    assert_equal 1, RunAllSigs.new.ident(1)
    assert_raises(Trustmark::PreconditionError) { RunAllSigs.new.ident(-1) }
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_wrapper_parameter_names_do_not_collide
    klass = Class.new do
      extend Trustmark
      contract do
        ensures { |trustmark_owner, result| result == trustmark_owner }
      end
      def ident(trustmark_owner) = trustmark_owner
    end
    assert_equal 4, klass.new.ident(4)
  end

  def test_class_eval_alias_and_signed_redefinition_after_the_first_call
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_eval_alias.rb")
    File.write(path, <<~RUBY)
      class EvalAlias
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |x, result| result >= x }
        end
        sig { params(x: Integer).returns(Integer) }
        def ident(x) = x + 10
      end
    RUBY
    load path
    EvalAlias.new.ident(1)
    File.write(path, <<~RUBY)
      EvalAlias.class_eval do
        alias_method :copy, :ident
        contract do
          ensures { |x, result| result >= x }
        end
        sig { params(x: Integer).returns(Integer) }
        def ident(x) = copy(x) + 1
      end
    RUBY
    load path
    assert_equal 12, EvalAlias.new.ident(1)
    assert_equal 11, EvalAlias.new.copy(1)
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_bare_module_function_keeps_uncontracted_methods
    mod = Module.new do
      extend Trustmark
      module_function
      def helper = 1
    end
    assert_equal 1, mod.helper
  end

  def test_trailing_private_does_not_affect_later_definitions
    klass = Class.new do
      extend Trustmark
      private
    end
    klass.send(:define_method, :later) { 1 }
    assert klass.public_method_defined?(:later)
  end

  def test_define_method_contracts_use_method_parameters
    klass = Class.new { extend Trustmark }
    klass.class_eval <<~RUBY, __FILE__, __LINE__ + 1
      contract do
        ensures { |a, result| result == a }
      end
      define_method(:same) { |a| a }
      def same(a) = a
    RUBY
    assert_equal 1, klass.new.same(1)
  end

  def test_prepend_before_and_after_extend
    extra = Module.new do
      def ident(x) = x
    end
    unsigned = Class.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      def ident(x) = x
    end
    unsigned.prepend(extra)
    assert_equal 1, unsigned.new.ident(1)

    # Signed prepend is covered by the fail-closed prepend test.
  ensure
  end

  def test_run_all_sig_blocks_with_inputs
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_run_all_inputs.rb")
    File.write(path, <<~RUBY)
      class RunAllInputs
        extend Trustmark
        extend T::Sig
        contract do
          inputs x: Integer
          ensures { |x, result| result == x }
        end
        sig { params(x: Integer).returns(Integer) }
        def ident(x) = x
      end
    RUBY
    load path
    T::Utils.run_all_sig_blocks
    assert_equal 1, RunAllInputs.new.ident(1)
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_visibility_methods_stay_private
    klass = Class.new { extend Trustmark }
    refute klass.singleton_class.public_method_defined?(:private)
    assert klass.singleton_class.private_method_defined?(:private)
  end

  def test_private_mode_survives_a_block_before_the_method
    klass = Class.new do
      extend Trustmark
      private
      %w[a b].map { |value| value }
      def destroy_everything; end
    end
    assert klass.private_method_defined?(:destroy_everything)

    contracted = Class.new do
      extend Trustmark
      private
      %w[a b].map { |value| value }
      contract do
        ensures { |result| true }
      end
      def destroy_everything; end
    end
    assert contracted.private_method_defined?(:destroy_everything)
  end

  def test_define_method_after_private_matches_plain_ruby
    plain = Class.new do
      private
      define_method(:macro) { 1 }
    end
    klass = Class.new do
      extend Trustmark
      private
      define_method(:macro) { 1 }
    end
    assert_equal plain.public_method_defined?(:macro), klass.public_method_defined?(:macro)
    assert_equal plain.private_method_defined?(:macro), klass.private_method_defined?(:macro)
  end

  def test_slow_sig_resolution_does_not_skip_other_threads
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_slow_sig.rb")
    File.write(path, <<~RUBY)
      class SlowSig
        extend Trustmark
        extend T::Sig
        contract do
          requires { |x| x >= 0 }
        end
        sig { params(x: Integer).returns(Integer) }
        def ident(x) = x
      end
    RUBY
    load path
    SlowSig.instance_variable_set(:@trustmark_resolution_delay, 0.02)
    results = 8.times.map do
      Thread.new do
        SlowSig.new.ident(-1)
        :passed
      rescue Trustmark::PreconditionError
        :checked
      end
    end.map(&:value)
    assert_equal [:checked] * 8, results
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_signed_prepend_fails_closed_and_unsigned_prepend_keeps_shared_modules
    shared = Module.new do
      def helper(x) = x
    end
    first = Class.new do
      prepend shared
    end
    second = Class.new do
      prepend shared
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      def helper(x) = x
    end
    assert_equal 1, first.new.helper(1)
    assert_equal 1, second.new.helper(1)

    frozen = Module.new do
      def ident(x) = x
    end
    frozen.freeze
    klass = Class.new do
      prepend frozen
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      def ident(x) = x
    end
    assert_equal 1, klass.new.ident(1)

    prepend_dirs = []
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_signed_prepend.rb")
    prepend_dirs << File.dirname(path)
    File.write(path, <<~RUBY)
      module SignedPrepend
        def ident(x) = super
      end
      class SignedAfter
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |x, result| result == x }
        end
        sig { params(x: Integer).returns(Integer) }
        def ident(x) = x
      end
      # SignedAfter is prepended only in the assertion below.

      class SignedBefore
        prepend SignedPrepend
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |x, result| result == x }
        end
        sig { params(x: Integer).returns(Integer) }
        def ident(x) = x
      end
    RUBY
    error = assert_raises(Trustmark::DeclarationError) { load path }
    assert_match(/prepended/, error.message)

    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_signed_prepend_after.rb")
    prepend_dirs << File.dirname(path)
    File.write(path, <<~RUBY)
      class SignedAfterCall
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |x, result| result == x }
        end
        sig { params(x: Integer).returns(Integer) }
        def ident(x) = x
      end
    RUBY
    load path
    SignedAfterCall.prepend(Module.new { def ident(x) = super })
    error = assert_raises(Trustmark::DeclarationError) { SignedAfterCall.new.ident(1) }
    assert_match(/prepended/, error.message)

    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_signed_prepend_unrelated.rb")
    prepend_dirs << File.dirname(path)
    File.write(path, <<~RUBY)
      class SignedUnrelatedPrepend
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |x, result| result == x }
        end
        sig { params(x: Integer).returns(Integer) }
        def ident(x) = x
      end
    RUBY
    load path
    SignedUnrelatedPrepend.prepend(Module.new { def helper(x) = x })
    assert_equal 1, SignedUnrelatedPrepend.new.ident(1)
    assert_equal 1, SignedUnrelatedPrepend.new.helper(1)
  ensure
    %w[SignedAfterCall SignedUnrelatedPrepend SignedBefore SignedAfter].each do |name|
      Object.send(:remove_const, name) if Object.const_defined?(name)
    end
    Array(prepend_dirs).each { |dir| FileUtils.remove_entry(dir) if File.directory?(dir) }
  end

  def test_forward_referenced_sig_constant_loads_like_plain_sorbet
    klass = Class.new do
      extend Trustmark
      extend T::Sig
      contract do
        ensures { |result| result.is_a?(ForwardWidget) }
      end
      sig { returns(ForwardWidget) }
      def build
        ForwardWidget.new
      end
    end
    Object.const_set(:ForwardWidget, Class.new) unless Object.const_defined?(:ForwardWidget)
    assert_instance_of ForwardWidget, klass.new.build
  ensure
    Object.send(:remove_const, :ForwardWidget) if Object.const_defined?(:ForwardWidget)
  end

  def test_class_eval_private_after_the_class_body_stays_private
    plain = Class.new
    plain.class_eval { private; def hidden = 1 }
    assert plain.private_method_defined?(:hidden)
    assert_raises(NoMethodError) { plain.new.hidden }

    contracted = Class.new { extend Trustmark }
    contracted.class_eval do
      private
      contract do
        ensures { |result| result == 1 }
      end
      def hidden = 1
    end
    assert contracted.private_method_defined?(:hidden)
    assert_raises(NoMethodError) { contracted.new.hidden }
    assert_equal 1, contracted.new.send(:hidden)
  end

  def test_signed_class_eval_string_redefinition_calls_the_new_body
    klass = Class.new do
      extend Trustmark
      extend T::Sig
      contract do
        ensures { |x, result| result >= x }
      end
      sig { params(x: Integer).returns(Integer) }
      def ident(x) = x + 1
    end
    assert_equal 2, klass.new.ident(1)
    klass.class_eval "def ident(x) = x"
    assert_equal 1, klass.new.ident(1)
  end

  def test_signed_redefinition_keeps_the_contract_before_and_after_the_first_call
    [true, false].product([false, true], [false, true]).each do |trustmark_first, call_first, resign|
      path = File.join(Dir.mktmpdir("trustmark"), "trustmark_redef_matrix_#{trustmark_first}_#{call_first}_#{resign}.rb")
      File.write(path, <<~RUBY)
        class RedefMatrix
          extend #{trustmark_first ? "Trustmark" : "T::Sig"}
          extend #{trustmark_first ? "T::Sig" : "Trustmark"}
          contract do
            ensures { |x, result| result >= x }
          end
          sig { params(x: Integer).returns(Integer) }
          def increase(x) = x + 1
        end
      RUBY
      load path
      klass = RedefMatrix
      klass.new.increase(1) if call_first
      resign_line = resign ? "sig { params(x: Integer).returns(Integer) }" : ""
      File.write(path, <<~RUBY)
        RedefMatrix.class_eval do
          #{resign_line}
          def increase(x) = 0
        end
      RUBY
      load path
      assert_raises(Trustmark::PostconditionError) { klass.new.increase(1) }
      assert_raises(TypeError) { klass.new.increase("1") } if resign
      ensure
      Object.send(:remove_const, :RedefMatrix) if Object.const_defined?(:RedefMatrix)
      FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
    end
  end

  def test_signed_alias_redefinition_before_the_first_call_keeps_the_contract
    [true, false].each do |trustmark_first|
      path = File.join(Dir.mktmpdir("trustmark"), "trustmark_alias_redef_#{trustmark_first}.rb")
      File.write(path, <<~RUBY)
        class AliasRedef#{trustmark_first ? "A" : "B"}
          extend #{trustmark_first ? "Trustmark" : "T::Sig"}
          extend #{trustmark_first ? "T::Sig" : "Trustmark"}
          contract do
            ensures { |x, result| result >= x }
          end
          sig { params(x: Integer).returns(Integer) }
          def ident(x) = x + 10
          alias_method :copy, :ident
          def ident(x) = 0
        end
      RUBY
      load path
      klass = Object.const_get("AliasRedef#{trustmark_first ? "A" : "B"}")
      assert_raises(Trustmark::PostconditionError) { klass.new.ident(1) }
      assert_equal 11, klass.new.copy(1)
    ensure
      FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
    end
  end

  def test_named_visibility_in_a_reopened_class_updates_the_wrapper_immediately
    klass = Class.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      def hidden(x) = x
    end
    klass.class_eval do
      private :hidden
    end
    assert_raises(NoMethodError) { klass.new.hidden(1) }
    assert_equal 1, klass.new.send(:hidden, 1)
  end

  def test_module_function_in_a_later_reopen_keeps_the_contract
    mod = Module.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      def ident(x) = x
    end
    mod.module_eval do
      module_function :ident
    end
    assert_equal 1, mod.ident(1)
  end

  def test_signed_alias_keeps_sorbet_type_checks
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_signed_alias_type.rb")
    File.write(path, <<~RUBY)
      class SignedAliasType
        extend Trustmark
        extend T::Sig
        sig { params(x: Integer).returns(Integer) }
        def ident(x) = x
        alias_method :copy, :ident
      end
    RUBY
    load path
    assert_raises(TypeError) { SignedAliasType.new.copy("1") }
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_named_visibility_changes_from_outside_update_the_wrapper
    klass = Class.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      def hidden(x) = x
    end
    klass.send(:private, :hidden)
    assert_raises(NoMethodError) { klass.new.hidden(1) }
    assert_equal 1, klass.new.send(:hidden, 1)

    klass.class_eval { public :hidden }
    assert_equal 1, klass.new.hidden(1)

    klass.class_eval { private :hidden }
    assert_raises(NoMethodError) { klass.new.hidden(1) }

    guarded = Class.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      private def hidden(x) = x
    end
    guarded.send(:public, :hidden)
    assert_equal 1, guarded.new.hidden(1)
    guarded.class_eval { protected :hidden }
    assert_raises(NoMethodError) { guarded.new.hidden(1) }
    assert_equal 1, guarded.new.send(:hidden, 1)
  end

  def test_class_definition_leaves_no_enabled_tracepoints
    before = enabled_tracepoints
    5.times { Class.new.extend(Trustmark) }
    outside = Class.new
    outside.extend(Trustmark)
    outside.send(:define_method, :later) { 1 }
    5.times do
      Class.new { extend Trustmark }
    end
    Class.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      def ident(x) = x
    end
    assert_equal before, enabled_tracepoints
  end

  def test_bare_private_does_not_carry_into_a_reopened_subclass
    parent = Class.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      def ident(x) = x
    end
    child = Class.new(parent) do
      private
      def hidden = 1
    end
    child.class_eval do
      def exposed = 2
    end
    assert child.private_method_defined?(:hidden)
    assert child.public_method_defined?(:exposed)
    assert_equal 2, child.new.exposed
  end

  def test_unsigned_contract_rejects_destructured_parameters
    error = assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract do
          ensures { |result| true }
        end
        def ident((left, right)) = left
      end
    end
    assert_equal "Trustmark supports required and optional positional parameters and keyword parameters", error.message
  end

  def test_signed_contracts_reject_destructured_forwarding_and_no_keyword_parameters
    shapes = {
      "destructured" => "def ident((a, b)) = a",
      "destructured_rest" => "def ident((a, b), *rest) = a",
      "forwarding" => "def ident(...) = 1",
      "no_keywords" => "def ident(**nil) = 1",
      "no_keywords_rest" => "def ident(*rest, **nil) = 1"
    }
    shapes.each do |label, source|
      klass_name = "TrustmarkShape#{label.split("_").map(&:capitalize).join}"
      path = File.join(Dir.mktmpdir("trustmark"), "trustmark_shape_#{label}.rb")
      File.write(path, <<~RUBY)
        require "trustmark"
        require "sorbet-runtime"
        class #{klass_name}
          extend Trustmark
          extend T::Sig
          contract do
            ensures { |result| true }
          end
          sig { returns(Integer) }
          #{source}
        end
      RUBY
      begin
        error = assert_raises(Trustmark::DeclarationError, label) { load path }
        assert_equal "Trustmark supports required and optional positional parameters and keyword parameters", error.message, label
        called = assert_raises(Trustmark::DeclarationError, label) { Object.const_get(klass_name).new.ident(1) }
        assert_equal error.message, called.message, label
      ensure
        FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
      end
    end
  end

  def test_signed_parameter_source_lookup_stays_in_the_enclosing_class_body
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_scoped_source.rb")
    File.write(path, <<~RUBY)
      require "trustmark"
      require "sorbet-runtime"
      module TrustmarkScopedDecoyTarget
      end
      class TrustmarkScopedSource
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |result| true }
        end
        sig { returns(Integer) }
        class Decoy
          def ident(a, b) = a + b
        end
        Class.new do
          def ident(a, b) = a + b
        end
        TrustmarkScopedDecoyTarget.class_eval do
          def ident(a, b) = a + b
        end
        Struct.new(:ignored) do
          def ident(a, b) = a + b
        end
        def ident(*args) = 1
      end
    RUBY
    begin
      error = assert_raises(Trustmark::DeclarationError) { load path }
      assert_equal "Trustmark supports required and optional positional parameters and keyword parameters", error.message
      called = assert_raises(Trustmark::DeclarationError) { TrustmarkScopedSource.new.ident(1) }
      assert_equal error.message, called.message
    ensure
      FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
    end
  end

  def test_unsigned_define_method_contract_ignores_same_name_definition_in_another_class
    klass = Class.new { extend Trustmark }
    $trustmark_unsigned_define_method_class = klass
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_unsigned_define_method_scope.rb")
    File.write(path, <<~RUBY)
      klass = $trustmark_unsigned_define_method_class
      klass.class_eval do
        contract do
          ensures { |value, result| result == value }
        end
        define_method(:ident) { |value| value }
      end
      class TrustmarkLaterSameName
        def ident(a, b) = a
      end
    RUBY
    begin
      load path
      assert_equal 1, klass.new.ident(1)
    ensure
      $trustmark_unsigned_define_method_class = nil
      FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
    end
  end

  def test_signed_contract_accepts_parameter_names_matching_wrapper_locals
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_parameter_name_collisions.rb")
    File.write(path, <<~RUBY)
      require "trustmark"
      require "sorbet-runtime"
      class TrustmarkParamNameBlock
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |value, result| result == value }
        end
        sig { params(block: Integer).returns(Integer) }
        def ident(block) = block
      end
      class TrustmarkParamNameCurrent
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |value, result| result == value }
        end
        sig { params(current: Integer).returns(Integer) }
        def ident(current) = current
      end
      class TrustmarkParamNameOwner
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |value, result| result == value }
        end
        sig { params(owner: Integer).returns(Integer) }
        def ident(owner) = owner
      end
      class TrustmarkParamNameName
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |value, result| result == value }
        end
        sig { params(name: Integer).returns(Integer) }
        def ident(name) = name
      end
      class TrustmarkParamNameArgs
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |value, result| result == value }
        end
        sig { params(args: Integer).returns(Integer) }
        def ident(args) = args
      end
      class TrustmarkParamNameCaptured
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |value, result| result == value }
        end
        sig { params(captured: Integer).returns(Integer) }
        def ident(captured) = captured
      end
    RUBY
    begin
      load path
      %i[
        TrustmarkParamNameBlock TrustmarkParamNameCurrent TrustmarkParamNameOwner
        TrustmarkParamNameName TrustmarkParamNameArgs TrustmarkParamNameCaptured
      ].each do |klass_name|
        assert_equal 7, Object.const_get(klass_name).new.ident(7), klass_name.to_s
      end

      unsigned = Class.new do
        extend Trustmark
        contract do
          ensures { |value, result| result == value }
        end
        def ident(captured) = captured
      end
      assert_equal 7, unsigned.new.ident(7)
    ensure
      FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
    end
  end

  def test_unsigned_redefinition_uses_current_parameters
    klass = Class.new do
      extend Trustmark
      contract do
      end
      def ident(left) = left
    end
    klass.class_eval { def ident(left, right) = left + right }
    assert_equal 3, klass.new.ident(1, 2)

    destructured = Class.new do
      extend Trustmark
      contract do
      end
      def ident(left) = left
    end
    error = assert_raises(Trustmark::DeclarationError) do
      destructured.class_eval { def ident((left, right)) = left }
    end
    assert_equal "Trustmark supports required and optional positional parameters and keyword parameters", error.message

    renamed = Class.new do
      extend Trustmark
      contract do
        inputs left: Integer
      end
      def ident(left) = left
    end
    error = assert_raises(Trustmark::DeclarationError) do
      renamed.class_eval { def ident(renamed) = renamed }
    end
    assert_equal "inputs must match method parameter names and order", error.message
  end

  def test_sig_types_may_contain_void_call_names
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_sig_proc_void.rb")
    File.write(path, <<~RUBY)
      require "trustmark"
      require "sorbet-runtime"
      class TrustmarkSigProcBlock
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |value, _callback, result| result == value }
        end
        sig { params(value: Integer, callback: T.proc.void).returns(Integer) }
        def ident(value, callback) = value
      end
    RUBY
    begin
      load path
      assert_equal 7, TrustmarkSigProcBlock.new.ident(7, -> {})
    ensure
      FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
    end
  end

  def test_later_modifier_in_another_class_does_not_block_a_plain_sig
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_later_modifier_unrelated.rb")
    File.write(path, <<~RUBY)
      require "trustmark"
      require "sorbet-runtime"
      class TrustmarkLaterModifierSubject
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |value, result| result == value }
        end
        sig { params(value: Integer).returns(Integer) }
        def ident(value) = value
      end
      class TrustmarkLaterUnrelated
        class << self
          def overridable(name) = name
          def override(name) = name
          def abstract(name) = name
        end
        overridable :ident
        override :ident
        abstract :ident
      end
    RUBY
    begin
      load path
      assert_equal 7, TrustmarkLaterModifierSubject.new.ident(7)
    ensure
      FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
    end
  end

  def test_class_eval_string_signed_contract_loads
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_class_eval_signed.rb")
    File.write(path, <<~RUBY)
      require "trustmark"
      require "sorbet-runtime"
      class TrustmarkClassEvalSigned
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |value, result| result == value }
        end
        class_eval <<~'SOURCE', __FILE__, __LINE__ + 1
          sig { params(value: Integer).returns(Integer) }
          def ident(value) = value
        SOURCE
      end
    RUBY
    begin
      load path
      assert_equal 7, TrustmarkClassEvalSigned.new.ident(7)
    ensure
      FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
    end
  end

  def test_source_parameters_follow_method_parameters_order
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_ordered_parameters.rb")
    File.write(path, <<~RUBY)
      class TrustmarkOrderedParameters
        def ident(first, second = :two, *rest, last, key:, option: 1, **keywords, &block)
          first
        end
      end
    RUBY
    begin
      load path
      method = TrustmarkOrderedParameters.instance_method(:ident)
      assert_equal(
        [
          [:req, :first], [:opt, :second], [:rest, :rest], [:req, :last],
          [:keyreq, :key], [:key, :option], [:keyrest, :keywords], [:block, :block]
        ],
        Trustmark::SorbetSource.source_parameters(:ident, method)
      )
    ensure
      FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
    end
  end

  def test_source_parameters_stop_at_the_innermost_class_body
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_scoped_source.rb")
    File.write(path, <<~RUBY)
      class TrustmarkScopeOuter
        class TrustmarkScopeInner
          class_eval <<~'SOURCE', __FILE__, __LINE__ + 1
            def ident(value) = value
          SOURCE
        end
        def ident(outer_placeholder, other) = outer_placeholder + other
      end
    RUBY
    begin
      line = File.read(path).lines.index { |text| text.include?("class_eval") } + 1
      stub = Struct.new(:source_location).new([path, line])
      assert_nil Trustmark::SorbetSource.source_parameters(:ident, stub)
    ensure
      FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
    end
  end

  def test_parentheses_in_sorbet_sig_call_chains
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_parenthesized_sig.rb")
    File.write(path, <<~RUBY)
      require "trustmark"
      require "sorbet-runtime"
      class TrustmarkParenPlain
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |value, result| result == value }
        end
        sig { (params(value: Integer).returns(Integer)) }
        def ident(value) = value
      end
      class TrustmarkParenAbstract
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |value, result| result == value }
        end
        sig { (abstract).params(value: Integer).returns(Integer) }
        def missing(value) = value
      end
    RUBY
    begin
      error = assert_raises(Trustmark::DeclarationError) { load path }
      assert_equal "Trustmark supports only a plain params/returns Sorbet sig", error.message
      assert_equal 7, TrustmarkParenPlain.new.ident(7)
    ensure
      FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
    end
  end

  def test_later_modifier_scope_respects_eval_blocks
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_modifier_scopes.rb")
    File.write(path, <<~RUBY)
      class TrustmarkModifierTarget
      end
      class TrustmarkModifierEvalSubject
        TrustmarkModifierTarget.class_eval do
          abstract :ident
        end
      end
      class TrustmarkModifierOuterDecoy
        TrustmarkModifierTarget.class_eval do
          # signature line marker
        end
        override :ident
      end
    RUBY
    begin
      lines = File.read(path).lines
      eval_line = lines.index { |text| text.include?("abstract :ident") } + 1
      decoy_line = lines.index { |text| text.include?("# signature line marker") } + 1
      stub = Struct.new(:source_location)
      error = assert_raises(Trustmark::DeclarationError) do
        Trustmark::SorbetSource.reject_later_modifiers!(nil, :ident, stub.new([path, eval_line]))
      end
      assert_equal "Trustmark supports only a plain params/returns Sorbet sig", error.message
      Trustmark::SorbetSource.reject_later_modifiers!(nil, :ident, stub.new([path, decoy_line]))
    ensure
      FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
    end
  end

  def test_later_modifier_inside_same_class_blocks_is_rejected
    calls = {
      "Iteration" => "        [nil].each { override :ident }",
      "ClassEval" => "        class_eval do\n          override :ident\n        end"
    }
    calls.each do |label, call|
      path = File.join(Dir.mktmpdir("trustmark"), "trustmark_later_block_#{label}.rb")
      File.write(path, <<~RUBY)
        require "trustmark"
        require "sorbet-runtime"
        class TrustmarkBlockModifier#{label}
          extend Trustmark
          extend T::Sig
          class << self
            def override(name) = name
          end
          contract do
            ensures { |value, result| result == value }
          end
          sig { params(value: Integer).returns(Integer) }
#{call}
          def ident(value) = value
        end
      RUBY
      begin
        error = assert_raises(Trustmark::DeclarationError) { load path }
        assert_equal "Trustmark supports only a plain params/returns Sorbet sig", error.message
      ensure
        FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
      end
    end
  end

  def enabled_tracepoints
    count = 0
    ObjectSpace.each_object(TracePoint) { |trace| count += 1 if trace.enabled? }
    count
  end

  def test_bare_private_does_not_carry_into_a_later_reopen
    klass = Class.new do
      extend Trustmark
      private
    end
    klass.class_eval do
      def later = 1
    end
    assert klass.public_method_defined?(:later)
    assert_equal 1, klass.new.later

    reopened = Class.new { extend Trustmark }
    reopened.class_eval { private }
    reopened.class_eval { def later = 1 }
    assert reopened.public_method_defined?(:later)

    sent = Class.new { extend Trustmark }
    sent.send(:private)
    sent.send(:define_method, :later) { 1 }
    assert sent.public_method_defined?(:later)

    evaluated = Class.new { extend Trustmark }
    evaluated.send(:private)
    evaluated.class_eval { def later = 1 }
    assert evaluated.public_method_defined?(:later)
  end

  def test_bare_protected_and_module_function_do_not_carry_forward
    klass = Class.new { extend Trustmark }
    klass.class_eval { protected }
    klass.class_eval { def later = 1 }
    assert klass.public_method_defined?(:later)

    mod = Module.new { extend Trustmark }
    mod.module_eval { module_function }
    mod.module_eval { def later = 1 }
    assert mod.public_method_defined?(:later)
    refute mod.respond_to?(:later)
  end

  def test_visibility_macros_accept_arrays_and_attr_helpers
    klass = Class.new do
      extend Trustmark
      attr_reader :plain
      private attr_reader :foo
      private attr_accessor :bar
      def baz = 1
      def qux = 2
      private [:baz, "qux"]
      private def hidden = 3
    end
    assert klass.private_method_defined?(:foo)
    assert klass.private_method_defined?(:bar)
    assert klass.private_method_defined?(:baz)
    assert klass.private_method_defined?(:qux)
    assert klass.private_method_defined?(:hidden)
    assert_raises(NoMethodError) { klass.new.foo }
    assert_equal 3, klass.new.send(:hidden)

    singleton = Class.new do
      extend Trustmark
      def self.cm = 4
      private_class_method [:cm]
    end
    assert singleton.singleton_class.private_method_defined?(:cm)
    assert_raises(NoMethodError) { singleton.cm }
    assert_equal 4, singleton.send(:cm)
  end

  def test_rejected_private_method_stays_private
    klass = Class.new { extend Trustmark }
    error = assert_raises(Trustmark::DeclarationError) do
      klass.class_eval do
        private
        contract do
          requires { |a, b| true }
        end
        def bad(x) = x
      end
    end
    assert_match(/required positional|positional/, error.message)
    assert klass.private_method_defined?(:bad)
    assert_raises(NoMethodError) { klass.new.bad(1) }
    assert_raises(Trustmark::DeclarationError) { klass.new.send(:bad, 1) }
  end

  def test_alias_method_fires_method_added_once
    seen = []
    klass = Class.new
    klass.extend(Trustmark)
    klass.define_singleton_method(:method_added) do |name|
      seen << name
      super(name)
    end
    klass.class_eval do
      def ident(x) = x
      alias_method :copy, :ident
    end
    assert_equal [:ident, :copy], seen
    assert_equal 1, klass.new.copy(1)
  end

  def test_alias_keyword_fires_method_added_once
    seen = []
    klass = Class.new
    klass.extend(Trustmark)
    klass.define_singleton_method(:method_added) do |name|
      seen << name
      super(name)
    end
    klass.class_eval "def ident(x) = x; alias copy ident"
    assert_equal [:ident, :copy], seen
    assert_equal 1, klass.new.copy(1)
  end

  def test_nested_signed_contract_runs_while_another_signature_resolves
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_nested_sig.rb")
    File.write(path, <<~RUBY)
      class NestedInner
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |x, result| result == x }
        end
        sig { params(x: Integer).returns(Integer) }
        def inner(x) = 0
      end

      class NestedOuter
        extend Trustmark
        extend T::Sig
        sig do
          begin
            NestedInner.new.inner(1)
            $nested_inner_skipped = true
          rescue Trustmark::PostconditionError
            $nested_inner_skipped = false
          end
          params(x: Integer).returns(Integer)
        end
        contract do
          ensures { |x, result| result == x }
        end
        def outer(x) = x
      end
    RUBY
    $nested_inner_skipped = nil
    load path
    assert_equal 1, NestedOuter.new.outer(1)
    assert_equal false, $nested_inner_skipped
  ensure
    $nested_inner_skipped = nil
    Object.send(:remove_const, :NestedOuter) if Object.const_defined?(:NestedOuter)
    Object.send(:remove_const, :NestedInner) if Object.const_defined?(:NestedInner)
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_alias_runs_the_contract
    klass = Class.new do
      extend Trustmark
      contract do
        requires { |x| x > 0 }
      end
      def ident(x) = x
      alias_method :copy, :ident
    end
    assert_raises(Trustmark::PreconditionError) { klass.new.copy(-1) }
    klass.class_eval "alias copy2 ident"
    assert_raises(Trustmark::PreconditionError) { klass.new.copy2(-1) }
  end

  def test_alias_replacement_keeps_the_contract
    klass = Class.new do
      extend Trustmark
      def other(x) = x
      contract do
        requires { |x| x > 0 }
      end
      def save(x) = x
      alias_method :save, :other
    end
    assert_raises(Trustmark::PreconditionError) { klass.new.save(-1) }
    assert_equal 1, klass.new.save(1)

    keyword = Class.new do
      extend Trustmark
      def other(x) = x
      contract do
        requires { |x| x > 0 }
      end
      def save(x) = x
    end
    keyword.class_eval "alias save other"
    assert_raises(Trustmark::PreconditionError) { keyword.new.save(-1) }
  end

  def test_signed_private_and_protected_methods_keep_visibility_after_the_first_call
    [true, false].product(%i[private protected]).each do |trustmark_first, visibility|
      path = File.join(Dir.mktmpdir("trustmark"), "trustmark_signed_vis_#{trustmark_first}_#{visibility}.rb")
      File.write(path, <<~RUBY)
        class SignedVis
          extend #{trustmark_first ? "Trustmark" : "T::Sig"}
          extend #{trustmark_first ? "T::Sig" : "Trustmark"}
          #{visibility}
          contract do
            ensures { |x, result| result == x }
          end
          sig { params(x: Integer).returns(Integer) }
          def hidden(x) = x
        end
      RUBY
      load path
      klass = SignedVis
      predicate = visibility == :private ? :private_method_defined? : :protected_method_defined?
      assert klass.public_send(predicate, :hidden)
      assert_equal 1, klass.new.send(:hidden, 1)
      assert klass.public_send(predicate, :hidden)
      refute klass.public_method_defined?(:hidden)
    ensure
      Object.send(:remove_const, :SignedVis) if Object.const_defined?(:SignedVis)
      FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
    end
  end

  def test_contract_wrapper_keeps_the_implementation_off_the_owner
    klass = Class.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      def ident(x) = x
    end
    refute_includes klass.private_instance_methods(false), :__trustmark_impl_ident
    refute klass.instance_methods(false).grep(/trustmark/).any?
    assert_equal 1, klass.new.ident(1)
  end

  def test_unsigned_anonymous_contracted_class_can_be_garbage_collected
    script = <<~'RUBY'
      require "trustmark"
      require "weakref"

      def weak_anonymous_contracted_classes(count)
        classes = count.times.map do
          Class.new do
            extend Trustmark
            contract do
              ensures { |x, result| result == x }
            end
            def ident(x) = x
          end
        end
        classes.each { |klass| raise "contract missing" unless klass.new.ident(1) == 1 }
        classes.map { |klass| WeakRef.new(klass) }
      end

      refs = nil
      Thread.new { refs = weak_anonymous_contracted_classes(40) }.join
      8.times { GC.start(full_mark: true, immediate_sweep: true) }
      collected = refs.count { |ref| !ref.weakref_alive? }
      abort "collected #{collected} of 40 anonymous contracted classes" if collected < 30
      puts collected
    RUBY
    child_env = ENV.keys.grep(/\A(?:BUNDLE_|BUNDLER_)/).to_h { |key| [key, nil] }
    child_env["RUBYOPT"] = nil
    child_env["RUBYLIB"] = nil
    output, status = Open3.capture2e(child_env, RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), "-e", script)
    assert status.success?, output
  end

  def test_contract_dispatch_does_not_need_objectspace_id2ref
    hidden = ObjectSpace.respond_to?(:_id2ref)
    if hidden
      ObjectSpace.singleton_class.class_eval do
        alias_method :__trustmark_removed_id2ref, :_id2ref
        remove_method :_id2ref
      end
    end

    klass = Class.new do
      extend Trustmark
      contract do
        requires { |x| x >= 0 }
        ensures { |x, result| result == x }
      end
      def ident(x) = x
    end
    assert_equal 1, klass.new.ident(1)
    assert_raises(Trustmark::PreconditionError) { klass.new.ident(-1) }
  ensure
    if hidden && ObjectSpace.respond_to?(:__trustmark_removed_id2ref)
      ObjectSpace.singleton_class.class_eval do
        alias_method :_id2ref, :__trustmark_removed_id2ref
        remove_method :__trustmark_removed_id2ref
      end
    end
  end

  def test_signed_and_unsigned_overrides_keep_the_owner_body
    [false, true].product([false, true]).each do |signed, contracted|
      parent = Class.new do
        def foo(x) = :parent
      end
      child = Class.new(parent)
      child.extend(T::Sig) if signed
      child.extend(Trustmark)
      child.class_eval do
        if contracted
          contract do
            ensures { |_x, result| result == :child }
          end
        end
        sig { params(x: Integer).returns(Symbol) } if signed
        def foo(x) = :child
      end
      instance = child.new
      3.times { assert_equal :child, instance.foo(1), [signed, contracted] }
      if signed
        assert_raises(TypeError) { instance.foo("a") }
      end
    end

    [false, true].product([false, true]).each do |signed, contracted|
      mod = Module.new do
        def foo(x) = :mod
      end
      child = Class.new
      child.include(mod)
      child.extend(T::Sig) if signed
      child.extend(Trustmark)
      child.class_eval do
        if contracted
          contract do
            ensures { |_x, result| result == :child }
          end
        end
        sig { params(x: Integer).returns(Symbol) } if signed
        def foo(x) = :child
      end
      instance = child.new
      3.times { assert_equal :child, instance.foo(1), [signed, contracted, :include] }
      if signed
        assert_raises(TypeError) { instance.foo("a") }
      end
    end
  end

  def test_runtime_only_signed_override_keeps_the_owner_body
    script = <<~'RUBY'
      require "trustmark/runtime"
      require "sorbet-runtime"
      Trustmark.enable!

      parent = Class.new { def foo(x) = :parent }
      child = Class.new(parent) do
        extend T::Sig
        extend Trustmark
        sig { params(x: Integer).returns(Symbol) }
        def foo(x) = :child
      end
      instance = child.new
      3.times { raise instance.foo(1).inspect unless instance.foo(1) == :child }
      begin
        instance.foo("a")
        raise "missing TypeError"
      rescue TypeError
      end

      mod = Module.new { def foo(x) = :mod }
      included = Class.new do
        include mod
        extend T::Sig
        extend Trustmark
        sig { params(x: Integer).returns(Symbol) }
        def foo(x) = :child
      end
      instance = included.new
      3.times { raise instance.foo(1).inspect unless instance.foo(1) == :child }
      begin
        instance.foo("a")
        raise "missing TypeError"
      rescue TypeError
      end
    RUBY
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), "-e", script)
    assert status.success?, output
  end

  def test_user_singleton_method_is_not_treated_as_module_function
    service = Class.new do
      extend Trustmark
      def self.call = 2
      private
      contract do
        ensures { |result| result == 1 }
      end
      def call = 1
    end
    assert_equal 2, service.call
    assert_equal 1, service.new.send(:call)

    mod = Module.new do
      extend Trustmark
      def self.call = :user
      private
      contract do
        ensures { |result| result == 1 }
      end
      def call = 1
    end
    assert_equal :user, mod.call

    helper = Module.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      def ident(x) = x
      module_function :ident
    end
    assert_equal 3, helper.ident(3)
    assert helper.private_method_defined?(:ident)
    broken = Module.new do
      extend Trustmark
      contract do
        requires { |x| x > 0 }
      end
      def ident(x) = x
      module_function :ident
    end
    assert_raises(Trustmark::PreconditionError) { broken.ident(-1) }
  end

  def test_rescued_wrapper_error_does_not_skip_later_contracts
    owner = Class.new { extend Trustmark }
    begin
      owner.class_eval do
        def self.call = 2
        private
        contract do
          ensures { |result| result == 1 }
        end
        def call = 1
      end
    rescue TypeError
    end

    owner.class_eval do
      contract do
        requires { |x| x >= 0 }
      end
      def ident(x) = x
    end
    assert_equal 1, owner.new.ident(1)
    assert_raises(Trustmark::PreconditionError) { owner.new.ident(-1) }
  end

  def weak_contracted_implementation(klass)
    token = Object.new
    ref = WeakRef.new(token)
    captured = token
    klass.send(:define_method, :ident) { |x| captured; x }
    ref
  end

  def test_redefinition_releases_the_previous_implementation
    klass = Class.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
    end
    ref = weak_contracted_implementation(klass)
    20.times do
      klass.class_eval do
        def ident(x) = x
      end
    end
    4.times { GC.start }
    refute ref.weakref_alive?
    assert_equal 4, klass.new.ident(4)
  end

  def test_signed_and_unsigned_parameter_names_do_not_collide_with_validator_locals
    names = %w[owner current block impl contract previous hidden names header list wrapper signature implementation visible state name]
    names.each do |parameter|
      path = File.join(Dir.mktmpdir("trustmark"), "trustmark_param_#{parameter}.rb")
      File.write(path, <<~RUBY)
        class Param#{parameter.capitalize}
          extend Trustmark
          extend T::Sig
          contract do
            ensures { |#{parameter}, result| result == #{parameter} }
          end
          sig { params(#{parameter}: Integer).returns(Integer) }
          def ident(#{parameter}) = #{parameter}
        end
      RUBY
      load path
      klass = Object.const_get("Param#{parameter.capitalize}")
      assert_equal 3, klass.new.ident(3), parameter
      assert_raises(TypeError) { klass.new.ident("3") }

      unsigned = Class.new do
        extend Trustmark
        contract do
          ensures { |value, result| result == value }
        end
        define_method(:ident) { |value| value }
      end
      unsigned.class_eval("def ident(#{parameter}) = #{parameter}")
      assert_equal 4, unsigned.new.ident(4), parameter
    ensure
      Object.send(:remove_const, "Param#{parameter.capitalize}") if Object.const_defined?("Param#{parameter.capitalize}")
      FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
    end
  end

  def test_pending_contract_attaches_to_alias_and_define_method
    aliased = Class.new do
      extend Trustmark
      def original(x) = x
      contract do
        requires { |x| x > 0 }
      end
      alias_method :copy, :original
      def later(x) = x
    end
    assert_raises(Trustmark::PreconditionError) { aliased.new.copy(-1) }
    assert_equal(-1, aliased.new.later(-1))

    defined = Class.new do
      extend Trustmark
      def original(x) = x
      contract do
        requires { |x| x > 0 }
      end
      define_method(:copy, instance_method(:original))
      def later(x) = x
    end
    assert_raises(Trustmark::PreconditionError) { defined.new.copy(-1) }
    assert_equal(-1, defined.new.later(-1))
  end

  def test_runtime_only_signed_owner_parameter_and_proc_sig
    script = <<~'RUBY'
      require "trustmark/runtime"
      require "sorbet-runtime"
      Trustmark.enable!
      path = ARGV.fetch(0)
      load path
      raise unless OwnerParamRuntime.new.ident(3) == 3
      raise unless ProcSigRuntime.new.ident(proc {}) == 1
    RUBY
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_runtime_only_names.rb")
    File.write(path, <<~RUBY)
      class OwnerParamRuntime
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |owner, result| result == owner }
        end
        sig { params(owner: Integer).returns(Integer) }
        def ident(owner) = owner
      end
      class ProcSigRuntime
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |_blk, result| result == 1 }
        end
        sig { params(blk: T.proc.void).returns(Integer) }
        def ident(blk) = 1
      end
    RUBY
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), "-e", script, path)
    assert status.success?, output
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_full_gem_runtime_accepts_a_proc_sig
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_proc_sig.rb")
    File.write(path, <<~RUBY)
      class ProcSig
        extend Trustmark
        extend T::Sig
        contract do
          ensures { |_blk, result| result == 1 }
        end
        sig { params(blk: T.proc.void).returns(Integer) }
        def ident(blk) = 1
      end
    RUBY
    load path
    assert_equal 1, ProcSig.new.ident(proc {})
  ensure
    Object.send(:remove_const, :ProcSig) if Object.const_defined?(:ProcSig)
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_pending_contract_before_a_class_method_does_not_attach_to_a_later_method
    klass = Class.new do
      extend Trustmark
      private
      def call(x) = x
      public
      contract do
        requires { |x| x > 0 }
      end
      def self.call(x) = :self_call
      def later(x) = x
    end
    assert_raises(Trustmark::PreconditionError) { klass.call(-1) }
    assert_equal :self_call, klass.call(1)
    assert_equal(-1, klass.new.later(-1))

    owner = Class.new { extend Trustmark }
    owner.class_eval do
      private
      def call(x) = x
      public
      contract do
        requires { |x| x > 0 }
      end
      def self.call(x) = :self_call
    end
    owner.class_eval do
      def later(x) = x
    end
    assert_equal(-1, owner.new.later(-1))
    assert_raises(Trustmark::PreconditionError) { owner.call(-1) }

    untouched = Class.new do
      extend Trustmark
      private
      def call(x) = x
      public
      def self.call(x) = :self_call
      def later(x) = x
    end
    assert_equal :self_call, untouched.call(-1)
    assert_equal(-1, untouched.new.later(-1))
  end

  def test_runtime_only_pending_contract_before_a_class_method_does_not_attach_to_a_later_method
    script = <<~'RUBY'
      require "trustmark/runtime"
      Trustmark.enable!

      klass = Class.new do
        extend Trustmark
        private
        def call(x) = x
        public
        contract { requires { |x| x > 0 } }
        def self.call(x) = :self_call
        def later(x) = x
      end
      begin
        klass.call(-1)
        raise "class method contract was skipped"
      rescue Trustmark::PreconditionError
      end
      raise unless klass.call(1) == :self_call
      raise unless klass.new.later(-1) == -1

      owner = Class.new { extend Trustmark }
      owner.class_eval do
        private
        def call(x) = x
        public
        contract { requires { |x| x > 0 } }
        def self.call(x) = :self_call
      end
      owner.class_eval { def later(x) = x }
      raise unless owner.new.later(-1) == -1
      begin
        owner.call(-1)
        raise "class method contract was skipped"
      rescue Trustmark::PreconditionError
      end

      untouched = Class.new do
        extend Trustmark
        private
        def call(x) = x
        public
        def self.call(x) = :self_call
        def later(x) = x
      end
      raise unless untouched.call(-1) == :self_call
      raise unless untouched.new.later(-1) == -1
    RUBY
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), "-e", script)
    assert status.success?, output
  end

  def test_signed_and_unsigned_module_function_keeps_the_public_contract
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_module_function_sig.rb")
    File.write(path, <<~RUBY)
      module SignedBareSigFirst
        extend T::Sig
        extend Trustmark
        module_function
        contract { requires { |cents| cents > 0 } }
        sig { params(cents: Integer).returns(Integer) }
        def charge(cents) = cents
      end

      module SignedBareTrustmarkFirst
        extend Trustmark
        extend T::Sig
        module_function
        contract { requires { |cents| cents > 0 } }
        sig { params(cents: Integer).returns(Integer) }
        def charge(cents) = cents
      end

      module SignedNamedSigFirst
        extend T::Sig
        extend Trustmark
        contract { requires { |cents| cents > 0 } }
        sig { params(cents: Integer).returns(Integer) }
        def charge(cents) = cents
        module_function :charge
      end

      module SignedNamedTrustmarkFirst
        extend Trustmark
        extend T::Sig
        contract { requires { |cents| cents > 0 } }
        sig { params(cents: Integer).returns(Integer) }
        def charge(cents) = cents
        module_function :charge
      end

      module UnsignedBare
        extend Trustmark
        module_function
        contract { requires { |cents| cents > 0 } }
        def charge(cents) = cents
      end

      module UnsignedNamed
        extend Trustmark
        contract { requires { |cents| cents > 0 } }
        def charge(cents) = cents
        module_function :charge
      end
    RUBY
    load path

    [
      SignedBareSigFirst,
      SignedBareTrustmarkFirst,
      SignedNamedSigFirst,
      SignedNamedTrustmarkFirst,
      UnsignedBare,
      UnsignedNamed
    ].each do |mod|
      assert_raises(Trustmark::PreconditionError, mod.name) { mod.charge(-5) }
      assert_equal 5, mod.charge(5), mod.name
      assert_raises(Trustmark::PreconditionError, mod.name) { mod.charge(-5) }
      assert mod.private_method_defined?(:charge), mod.name
      if mod.name.start_with?("Signed")
        assert_raises(TypeError, mod.name) { mod.charge(5.0) }
        assert_raises(Trustmark::PreconditionError, mod.name) { mod.send(:charge, -5) }
      end
    end
  ensure
    %w[
      SignedBareSigFirst SignedBareTrustmarkFirst SignedNamedSigFirst
      SignedNamedTrustmarkFirst UnsignedBare UnsignedNamed
    ].each do |name|
      Object.send(:remove_const, name) if Object.const_defined?(name)
    end
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_runtime_only_signed_and_unsigned_module_function_keeps_the_public_contract
    dir = Dir.mktmpdir("trustmark-runtime-only-module-function-sig")
    path = File.join(dir, "module_function_sig.rb")
    File.write(path, <<~RUBY)
      module SignedBareSigFirst
        extend T::Sig
        extend Trustmark
        module_function
        contract { requires { |cents| cents > 0 } }
        sig { params(cents: Integer).returns(Integer) }
        def charge(cents) = cents
      end

      module SignedBareTrustmarkFirst
        extend Trustmark
        extend T::Sig
        module_function
        contract { requires { |cents| cents > 0 } }
        sig { params(cents: Integer).returns(Integer) }
        def charge(cents) = cents
      end

      module SignedNamedSigFirst
        extend T::Sig
        extend Trustmark
        contract { requires { |cents| cents > 0 } }
        sig { params(cents: Integer).returns(Integer) }
        def charge(cents) = cents
        module_function :charge
      end

      module SignedNamedTrustmarkFirst
        extend Trustmark
        extend T::Sig
        contract { requires { |cents| cents > 0 } }
        sig { params(cents: Integer).returns(Integer) }
        def charge(cents) = cents
        module_function :charge
      end

      module UnsignedBare
        extend Trustmark
        module_function
        contract { requires { |cents| cents > 0 } }
        def charge(cents) = cents
      end

      module UnsignedNamed
        extend Trustmark
        contract { requires { |cents| cents > 0 } }
        def charge(cents) = cents
        module_function :charge
      end
    RUBY
    script = <<~'RUBY'
      require "trustmark/runtime"
      require "sorbet-runtime"
      Trustmark.enable!
      load ARGV.fetch(0)
      [
        SignedBareSigFirst,
        SignedBareTrustmarkFirst,
        SignedNamedSigFirst,
        SignedNamedTrustmarkFirst,
        UnsignedBare,
        UnsignedNamed
      ].each do |mod|
        begin
          mod.charge(-5)
          raise "#{mod}: missing first precondition"
        rescue Trustmark::PreconditionError
        end
        raise "#{mod}: valid call failed" unless mod.charge(5) == 5
        begin
          mod.charge(-5)
          raise "#{mod}: missing later precondition"
        rescue Trustmark::PreconditionError
        end
        raise "#{mod}: instance copy is not private" unless mod.private_method_defined?(:charge)
        next unless mod.name.start_with?("Signed")

        begin
          mod.charge(5.0)
          raise "#{mod}: missing TypeError"
        rescue TypeError
        end
        begin
          mod.send(:charge, -5)
          raise "#{mod}: private copy dropped the contract"
        rescue Trustmark::PreconditionError
        end
      end
    RUBY
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), "-e", script, path)
    assert status.success?, output
  ensure
    FileUtils.remove_entry(dir) if dir && File.directory?(dir)
  end

  def test_unsigned_prepend_before_the_definition_keeps_a_valid_call
    extra = Module.new do
      def ident(x) = super
    end
    klass = Class.new do
      prepend extra
      extend Trustmark
      contract do
        ensures { |x, result| result == x }
      end
      def ident(x) = x
    end
    assert_equal 1, klass.new.ident(1)
  end
end
