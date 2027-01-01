# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"

class DisabledDslTest < Minitest::Test
  CASES = {
    "instance" => <<~RUBY,
      class DslInstance
        extend Trustmark
        contract { requires { |value| value > 0 } }
        def call(value) = value
      end
      RESULT = DslInstance.new.call(-1)
    RUBY
    "def_self" => <<~RUBY,
      class DslSelf
        extend Trustmark
        contract { requires { |value| value > 0 } }
        def self.call(value) = value
      end
      RESULT = DslSelf.call(-1)
    RUBY
    "singleton_class" => <<~RUBY,
      class DslSingleton
        extend Trustmark
        class << self
          contract { requires { |value| value > 0 } }
          def call(value) = value
        end
      end
      RESULT = DslSingleton.call(-1)
    RUBY
    "singleton_without_contract" => <<~RUBY,
      class DslSingletonPlain
        extend Trustmark
        class << self
          def call(value) = value
        end
      end
      RESULT = DslSingletonPlain.call(-1)
    RUBY
    "module_function" => <<~RUBY,
      module DslModuleFunction
        extend Trustmark
        contract { requires { |value| value > 0 } }
        def call(value) = value
        module_function :call
      end
      RESULT = DslModuleFunction.call(-1)
    RUBY
    "alias" => <<~RUBY,
      class DslAlias
        extend Trustmark
        def original(value) = value
        contract { requires { |value| value > 0 } }
        alias call original
      end
      RESULT = DslAlias.new.call(-1)
    RUBY
    "signed_singleton" => <<~RUBY
      require "sorbet-runtime"
      class DslSignedSingleton
        extend Trustmark
        extend T::Sig
        class << self
          extend T::Sig
          contract { requires { |value| value > 0 } }
          sig { params(value: Integer).returns(Integer) }
          def call(value) = value
        end
      end
      RESULT = DslSignedSingleton.call(-1)
    RUBY
  }.freeze

  INERT_CASES = {
    "file_less_class_eval_self" => <<~RUBY,
      class DslFileLessClassEvalSelf
        extend Trustmark
        class_eval(<<~EVAL)
          contract { requires { |value| value > 0 } }
          def self.call(value) = value
        EVAL
      end
      RESULT = DslFileLessClassEvalSelf.call(-1)
    RUBY
    "file_less_class_eval_singleton" => <<~RUBY,
      class DslFileLessClassEvalSingleton
        extend Trustmark
        class_eval(<<~EVAL)
          class << self
            contract { requires { |value| value > 0 } }
            def call(value) = value
          end
        EVAL
      end
      RESULT = DslFileLessClassEvalSingleton.call(-1)
    RUBY
    "file_less_module_eval_self" => <<~RUBY,
      class DslFileLessModuleEvalSelf
        extend Trustmark
        module_eval(<<~EVAL)
          contract { requires { |value| value > 0 } }
          def self.call(value) = value
        EVAL
      end
      RESULT = DslFileLessModuleEvalSelf.call(-1)
    RUBY
    "block_generated_eval" => <<~RUBY,
      class DslBlockGeneratedEval
        extend Trustmark
        class_eval do
          contract { requires { |value| value > 0 } }
          singleton_class.define_method(:call) { |value| value }
        end
      end
      RESULT = DslBlockGeneratedEval.call(-1)
    RUBY
    "file_less_eval_generated" => <<~RUBY
      class DslFileLessEvalGenerated
        extend Trustmark
        class_eval(<<~EVAL)
          class << self
            contract { requires { |value| value > 0 } }
            define_method(:call) { |value| value }
          end
        EVAL
      end
      RESULT = DslFileLessEvalGenerated.call(-1)
    RUBY
  }.freeze

  NAMED_EVAL_INERT_CASES = {
    "named_eval_escaped_self" => <<~RUBY,
      klass = Class.new do
        extend Trustmark
        class_eval("contract { requires { |value| value > 0 } }\\ndef self.call(value) = value", __FILE__, __LINE__ + 1)
      end
      RESULT = klass.call(-1)
    RUBY
    "named_eval_interpolated_self" => <<~RUBY,
      klass = Class.new do
        extend Trustmark
        minimum = 0
        class_eval(<<~EVAL, __FILE__, __LINE__ + 1)
          contract { requires { |value| value > \#{minimum} } }
          def self.call(value) = value
        EVAL
      end
      RESULT = klass.call(-1)
    RUBY
    "named_eval_variable_self" => <<~RUBY,
      klass = Class.new do
        extend Trustmark
        source = <<~EVAL
          contract { requires { |value| value > 0 } }
          def self.call(value) = value
        EVAL
        class_eval(source, __FILE__, __LINE__ + 1)
      end
      RESULT = klass.call(-1)
    RUBY
    "named_eval_generated_interpolated" => <<~RUBY
      klass = Class.new do
        extend Trustmark
        contract { requires { |value| value > 0 } }
        class_eval(<<~EVAL, __FILE__, __LINE__ + 1)
          define_singleton_method(:call) { |value| value }
        EVAL
      end
      RESULT = klass.call(-1)
    RUBY
  }.freeze

  def test_dsl_entry_points_load_and_enforce_only_when_enabled
    %w[trustmark trustmark-runtime].each do |library|
      [false, true].each do |enabled|
        CASES.each do |name, body|
          status, stdout, stderr = run_case(library, enabled, body)
          detail = "#{stdout}#{stderr}"
          assert status, "#{library} enabled=#{enabled} #{name}: #{detail}"
          if enabled && name != "singleton_without_contract"
            assert_match(/PreconditionError/, stdout, "#{library} enabled #{name}: #{detail}")
          else
            assert_equal "-1", stdout.strip, "#{library} disabled #{name}: #{detail}"
          end
        end
      end
    end
  end

  def test_disabled_file_less_eval_singleton_methods_are_inert
    INERT_CASES.each do |name, body|
      %w[trustmark trustmark-runtime].each do |library|
        status, stdout, stderr = run_case(library, false, body)
        detail = "#{stdout}#{stderr}"
        assert status, "#{library} disabled #{name}: #{detail}"
        assert_equal "-1", stdout.strip, "#{library} disabled #{name}: #{detail}"
      end
    end
  end

  def test_disabled_named_eval_singleton_methods_are_inert
    NAMED_EVAL_INERT_CASES.each do |name, body|
      %w[trustmark trustmark-runtime].each do |library|
        status, stdout, stderr = run_case(library, false, body)
        detail = "#{stdout}#{stderr}"
        assert status, "#{library} disabled #{name}: #{detail}"
        assert_equal "-1", stdout.strip, "#{library} disabled #{name}: #{detail}"
      end
    end
  end

  def test_disable_after_enable_keeps_singleton_contract_loadable
    script = <<~RUBY
      require "trustmark"
      Trustmark.disable!
      class DslDisableAfter
        extend Trustmark
        class << self
          contract { requires { |value| value > 0 } }
          def call(value) = value
        end
      end
      print DslDisableAfter.call(-1)
    RUBY
    output, error, status = Open3.capture3(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), "-e", script)
    assert status.success?, "#{output}#{error}"
    assert_equal "-1", output
  end

  private

  def run_case(library, enabled, body)
    setup = if library == "trustmark-runtime"
      enabled ? "Trustmark.enable!" : ""
    else
      enabled ? "" : "Trustmark.disable!"
    end
    Dir.mktmpdir("trustmark-disabled-dsl") do |dir|
      path = File.join(dir, "case.rb")
      File.write(path, <<~RUBY)
        require #{library.inspect}
        #{setup}
        begin
          #{body}
          print RESULT
        rescue Trustmark::PreconditionError
          print "PreconditionError"
        end
      RUBY
      output, error, status = Open3.capture3(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), path)
      [status.success?, output, error]
    end
  end
end
