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

    probe = full.fetch("keyword/probe")
    assert_equal "accept", probe["status"], probe.inspect
    assert_equal [2, "s", :k, nil, true, false, [], {}], probe["value"]

    LiteralDefaultCases::NON_ASCII.each do |entry|
      outcome = full.fetch("nonascii/#{entry[:id]}")
      assert_equal "accept", outcome["status"], "nonascii/#{entry[:id]}: #{outcome.inspect}"
      assert_equal entry[:value], outcome["value"], "nonascii/#{entry[:id]}"
    end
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
