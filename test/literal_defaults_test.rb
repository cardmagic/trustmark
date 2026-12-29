# frozen_string_literal: true

require "minitest/autorun"
require "trustmark"
require "open3"
require "rbconfig"
require "tmpdir"
require_relative "literal_default_cases"

class LiteralDefaultsTest < Minitest::Test
  def test_full_gem_and_runtime_only_agree_on_literal_defaults
    full = LiteralDefaultCases.results
    runtime = runtime_only_results
    assert_equal full.keys, runtime.keys
    full.each do |key, outcome|
      assert_equal outcome, runtime[key], key
    end

    LiteralDefaultCases::ACCEPT.each do |entry|
      %w[positional keyword].each do |shape|
        outcome = full.fetch("#{shape}/#{entry[:id]}")
        assert_equal "accept", outcome["status"], "#{shape}/#{entry[:id]}: #{outcome.inspect}"
        if entry[:value].nil?
          assert_nil outcome["value"], "#{shape}/#{entry[:id]}"
        else
          assert_equal entry[:value], outcome["value"], "#{shape}/#{entry[:id]}"
        end
        if entry[:fresh]
          assert_equal true, outcome["fresh"], "#{shape}/#{entry[:id]} fresh"
          assert_equal true, outcome["isolated"], "#{shape}/#{entry[:id]} isolated"
        end
      end
    end

    LiteralDefaultCases::REJECT.each do |entry|
      %w[positional keyword].each do |shape|
        outcome = full.fetch("#{shape}/#{entry[:id]}")
        assert_equal "reject", outcome["status"], "#{shape}/#{entry[:id]}: #{outcome.inspect}"
        assert_match(/literal default/, outcome["message"], "#{shape}/#{entry[:id]}")
      end
    end

    %w[empty_percent_words empty_percent_symbols empty_percent_words_capital empty_percent_symbols_capital percent_words percent_symbols percent_words_capital percent_symbols_capital].each do |id|
      %w[positional keyword].each do |shape|
        outcome = full.fetch("#{shape}/#{id}")
        assert_equal "reject", outcome["status"], "#{shape}/#{id}: #{outcome.inspect}"
        assert_equal outcome, runtime.fetch("#{shape}/#{id}"), "#{shape}/#{id}"
      end
    end

    LiteralDefaultCases::ENCODINGS.each do |entry|
      outcome = full.fetch("encoding/#{entry[:id]}")
      assert_equal "accept", outcome["status"], "encoding/#{entry[:id]}: #{outcome.inspect}"
      assert_equal outcome["plain"], outcome["contracted"], "encoding/#{entry[:id]}"
      assert_equal entry[:encoding], outcome["encoding"], "encoding/#{entry[:id]}"
      assert_equal entry[:frozen], outcome["frozen"], "encoding/#{entry[:id]}"
      assert_equal outcome, runtime.fetch("encoding/#{entry[:id]}"), "encoding/#{entry[:id]}"
    end

    probe = full.fetch("keyword/probe")
    assert_equal "accept", probe["status"], probe.inspect
    assert_equal [2, "s", :k, nil, true, false, [], {}], probe["value"]

    LiteralDefaultCases::NON_ASCII.each do |entry|
      outcome = full.fetch("nonascii/#{entry[:id]}")
      assert_equal "accept", outcome["status"], "nonascii/#{entry[:id]}: #{outcome.inspect}"
      assert_equal entry[:value], outcome["value"], "nonascii/#{entry[:id]}"
    end

    LiteralDefaultCases::LAYOUT.each do |entry|
      outcome = full.fetch("layout/#{entry[:id]}")
      assert_equal "accept", outcome["status"], "layout/#{entry[:id]}: #{outcome.inspect}"
      assert_equal entry[:value], outcome["value"], "layout/#{entry[:id]}"
    end
  end

  def test_none_result_is_a_normal_return_value
    optional = Class.new do
      extend Trustmark
      contract { ensures { |x, result| result == :none } }
      def sample(x = 1) = :none
    end
    assert_equal :none, optional.new.sample

    keyword = Class.new do
      extend Trustmark
      contract { ensures { |x:, result:| result == :none } }
      def sample(x: 1) = :none
    end
    assert_equal :none, keyword.new.sample
  end

  def test_postcondition_does_not_call_result_equality_for_bookkeeping
    boom = Class.new do
      def ==(_other)
        raise "eq called"
      end
    end
    Object.const_set(:TrustmarkBoomResult, boom)
    klass = Class.new do
      extend Trustmark
      contract { ensures { |x, result| true } }
      def sample(x = 1) = TrustmarkBoomResult.new
    end
    assert_instance_of boom, klass.new.sample
    Object.send(:remove_const, :TrustmarkBoomResult)
  end

  def test_define_method_optional_block_parameter_is_rejected
    error = assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |a| true } }
        define_method(:sample) { |a = 1| a }
      end
    end
    assert_equal "Trustmark cannot recover literal defaults without method source", error.message

    script = <<~'RUBY'
      require "trustmark-runtime"
      Trustmark.enable!
      begin
        Class.new do
          extend Trustmark
          contract { requires { |a| true } }
          define_method(:sample) { |a = 1| a }
        end
        abort "define_method optional block was accepted"
      rescue Trustmark::DeclarationError => error
        abort error.message unless error.message == "Trustmark cannot recover literal defaults without method source"
      end
    RUBY
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), "-e", script)
    assert status.success?, output
  end

  def test_required_positional_wrapper_skips_default_and_keyword_work
    called = false
    original = Trustmark::MethodShape.method(:defaults)
    Trustmark::MethodShape.define_singleton_method(:defaults) do |*args|
      called = true
      original.call(*args)
    end
    klass = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      def inc(x) = x + 1
    end
    assert_equal 2, klass.new.inc(1)
    refute called
    state = klass.instance_variable_get(:@trustmark_wrapper_state).fetch(:inc)
    assert_equal :required_positional, state[:wrapper_path]
    refute state.key?(:defaults)
  ensure
    Trustmark::MethodShape.define_singleton_method(:defaults, original) if original
  end

  def test_keyword_predicates_must_match_the_method_shape
    error = assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |a:| a > 0 } }
        def m(a) = a
      end
    end
    assert_match(/predicate/, error.message)

    error = assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { ensures { |result:| result == 1 } }
        def n = 1
      end
    end
    assert_match(/predicate/, error.message)

    error = assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |a:, extra:| true } }
        def labeled(a:) = a
      end
    end
    assert_match(/predicate/, error.message)
  end

  def test_reserved_keyword_default_is_bound
    klass = Class.new do
      extend Trustmark
      contract { requires { |name| true } }
      def tag(class: nil)
        binding.local_variable_get(:class)
      end
    end
    assert_nil klass.new.tag
    assert_equal "x", klass.new.tag(class: "x")
  end

  def test_frozen_string_literal_after_leading_comments
    Dir.mktmpdir("trustmark-frozen-magic") do |dir|
      path = File.join(dir, "frozen_magic.rb")
      File.write(path, <<~RUBY)
        # comment one
        # comment two
        # frozen_string_literal: true
        class TrustmarkFrozenMagicDefault
          extend Trustmark
          contract { requires { |s| true } }
          def sample(s = "zz") = s
        end
      RUBY
      load path
      assert_predicate TrustmarkFrozenMagicDefault.new.sample, :frozen?
    ensure
      Object.send(:remove_const, :TrustmarkFrozenMagicDefault) if Object.const_defined?(:TrustmarkFrozenMagicDefault)
    end
  end

  def test_emacs_frozen_string_literal_freezes_contracted_defaults
    Dir.mktmpdir("trustmark-frozen-emacs") do |dir|
      path = File.join(dir, "frozen_emacs.rb")
      File.write(path, <<~RUBY)
        # -*- frozen_string_literal: true -*-
        class TrustmarkFrozenEmacsDefault
          extend Trustmark
          contract { requires { |s| true } }
          def sample(s = "zz") = s
        end
      RUBY
      load path
      assert_predicate TrustmarkFrozenEmacsDefault.new.sample, :frozen?
    ensure
      Object.send(:remove_const, :TrustmarkFrozenEmacsDefault) if Object.const_defined?(:TrustmarkFrozenEmacsDefault)
    end
  end

  def test_runtime_only_shape_fixes_match_full_gem
    Dir.mktmpdir("trustmark-runtime-shapes") do |dir|
      path = File.join(dir, "runtime_shapes.rb")
      File.write(path, <<~'RUBY')
        require "trustmark-runtime"
        Trustmark.enable!

        keyword_block = Class.new do
          extend Trustmark
          contract do
            requires { |x:| x > 0 }
            ensures { |x:, result:| result == x }
          end
          def run(x: 1, &blk) = x
        end
        abort "keyword block value" unless keyword_block.new.run(x: 2) {} == 2
        begin
          keyword_block.new.run(x: 0) {}
          abort "keyword block precondition skipped"
        rescue Trustmark::PreconditionError
        end

        alias_class = Class.new do
          extend Trustmark
          contract { requires { |a| a > 0 } }
          def add(a = 1) = a
          contract { requires { |a| a > 0 } }
          alias_method :copy, :add
        end
        abort "alias default" unless alias_class.new.copy == 1
        abort "alias argument" unless alias_class.new.copy(4) == 4
        begin
          alias_class.new.copy(-1)
          abort "alias precondition skipped"
        rescue Trustmark::PreconditionError
        end

        begin
          Class.new do
            extend Trustmark
            contract { requires { |a, b| true } }
            def sample(a = 1, b) = [a, b]
          end
          abort "post-required parameter was accepted"
        rescue Trustmark::DeclarationError => error
          abort error.message unless error.message.include?("required parameters after optional")
        end
      RUBY
      output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), path)
      assert status.success?, output
    end
  end

  private

  def runtime_only_results
    cases = File.expand_path("literal_default_cases.rb", __dir__)
    Dir.mktmpdir("trustmark-literal-defaults-runtime") do |dir|
      dump = File.join(dir, "results.marshal")
      script = <<~RUBY
        require "trustmark-runtime"
        Trustmark.enable!
        require #{cases.inspect}
        File.binwrite(#{dump.inspect}, Marshal.dump(LiteralDefaultCases.results))
      RUBY
      output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), "-e", script)
      assert status.success?, output
      Marshal.load(File.binread(dump))
    end
  end
end
