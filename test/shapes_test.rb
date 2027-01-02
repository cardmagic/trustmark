# frozen_string_literal: true

require "minitest/autorun"
require_relative "tracepoint_helper"
require "trustmark"
require "sorbet-runtime"
require "open3"
require "rbconfig"
require "tmpdir"
require "fileutils"
require "json"

class ShapesTest < Minitest::Test
  def test_optional_positional_defaults_are_bound_before_predicates
    seen = nil
    klass = Class.new do
      extend Trustmark
      contract do
        requires { |x, y| seen = [x, y]; y >= 0 }
        ensures { |x, y, result| result == x + y }
      end
      def add(x, y = 2)
        x + y
      end
    end
    assert_equal 5, klass.new.add(3)
    assert_equal [3, 2], seen
    assert_equal 7, klass.new.add(3, 4)
    assert_raises(Trustmark::PreconditionError) { klass.new.add(3, -1) }
  end

  def test_required_and_optional_keywords
    klass = Class.new do
      extend Trustmark
      contract do
        requires { |name:, count:| !name.empty? && count >= 0 }
        ensures { |name:, count:, result:| result == "#{name}:#{count}" }
      end
      def label(name:, count: 1)
        "#{name}:#{count}"
      end
    end
    assert_equal "a:1", klass.new.label(name: "a")
    assert_equal "a:3", klass.new.label(name: "a", count: 3)
    assert_raises(Trustmark::PreconditionError) { klass.new.label(name: "") }
    assert_raises(ArgumentError) { klass.new.label }
  end

  def test_positional_predicates_see_bound_keyword_values
    klass = Class.new do
      extend Trustmark
      contract do
        requires { |name, count| !name.empty? && count >= 0 }
      end
      def label(name:, count: 1)
        "#{name}:#{count}"
      end
    end
    assert_equal "a:1", klass.new.label(name: "a")
  end

  def test_non_literal_default_is_rejected
    error = assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract do
          requires { |x| true }
        end
        def add(x = Object.new)
          x
        end
      end
    end
    assert_match(/literal default/, error.message)
  end

  def test_keyword_predicates_ignore_block_parameter
    klass = Class.new do
      extend Trustmark
      contract do
        requires { |x:| x > 0 }
        ensures { |x:, result:| result == x }
      end
      def run(x: 1, &blk) = x
    end
    assert_equal 2, klass.new.run(x: 2) { raise "unused block" }
    assert_raises(Trustmark::PreconditionError) { klass.new.run(x: 0) {} }
  end

  def test_required_parameter_after_optional_is_rejected
    error = assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |a, b| true } }
        def sample(a = 1, b) = [a, b]
      end
    end
    assert_match(/required parameters after optional parameters/, error.message)
  end

  def test_repeated_underscore_positional_parameters_are_supported
    klass = Class.new do
      extend Trustmark
      contract { requires { |first, second, b| first == second && b > 0 } }
      def pair(_a, _a, b = 2) = b
    end
    assert_equal 2, klass.new.pair(1, 1)
    assert_equal 3, klass.new.pair(1, 1, 3)
    assert_raises(Trustmark::PreconditionError) { klass.new.pair(1, 1, 0) }
  end

  def test_pending_contract_on_alias_of_wrapped_defaulted_method_recovers_defaults
    klass = Class.new do
      extend Trustmark
      contract { requires { |a| a > 0 } }
      def add(a = 1) = a
      contract { requires { |a| a > 0 } }
      alias_method :copy, :add
    end
    assert_equal 1, klass.new.copy
    assert_equal 4, klass.new.copy(4)
    assert_raises(Trustmark::PreconditionError) { klass.new.copy(-1) }
  end

  def test_same_line_redefinition_is_rejected_as_ambiguous
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_same_line_default.rb")
    File.write(path, <<~RUBY)
      require "trustmark"
      class TrustmarkSameLineDefault
        extend Trustmark
        contract { requires { |x| x > 0 } }
        def sample(x = 1) = x; def sample(x = 2) = x
      end
    RUBY
    error = assert_raises(Trustmark::DeclarationError) { load path }
    assert_match(/cannot recover literal defaults without method source/, error.message)
  ensure
    Object.send(:remove_const, :TrustmarkSameLineDefault) if Object.const_defined?(:TrustmarkSameLineDefault)
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_emacs_style_frozen_string_literal_magic_comment
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_emacs_frozen.rb")
    File.write(path, <<~RUBY)
      # -*- frozen_string_literal: true -*-
      require "trustmark"
      class TrustmarkEmacsFrozen
        extend Trustmark
        contract { requires { |value| value.frozen? } }
        def sample(value = "hi") = value
      end
    RUBY
    load path
    assert_predicate TrustmarkEmacsFrozen.new.sample, :frozen?
  ensure
    Object.send(:remove_const, :TrustmarkEmacsFrozen) if Object.const_defined?(:TrustmarkEmacsFrozen)
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_pending_contract_rejects_a_generated_singleton_method
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_generated_singleton.rb")
    File.write(path, generated_singleton_source("trustmark"))
    error = assert_raises(Trustmark::DeclarationError) { load path }
    assert_match(/does not support singleton methods/, error.message)
  ensure
    Object.send(:remove_const, :GeneratedSingletonContract) if Object.const_defined?(:GeneratedSingletonContract)
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_runtime_only_pending_contract_rejects_a_generated_singleton_method
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_runtime_generated_singleton.rb")
    File.write(path, generated_singleton_source("trustmark-runtime"))
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), path)
    refute status.success?, output
    assert_match(/does not support singleton methods/, output)
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_module_function_defaults_are_recovered
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_module_function_defaults.rb")
    File.write(path, module_function_defaults_source("trustmark"))
    load path
    assert_equal 1, ModuleFunctionNamedDefault.bump
    assert_equal 4, ModuleFunctionNamedDefault.bump(4)
    assert_equal "k", ModuleFunctionNamedKeyword.tag
    assert_equal 1, ModuleFunctionBareDefault.bump
    assert_equal "k", ModuleFunctionBareKeyword.tag
    assert_raises(Trustmark::PreconditionError) { ModuleFunctionNamedDefault.bump(-1) }
  ensure
    %i[ModuleFunctionNamedDefault ModuleFunctionNamedKeyword ModuleFunctionBareDefault ModuleFunctionBareKeyword].each do |name|
      Object.send(:remove_const, name) if Object.const_defined?(name)
    end
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_runtime_only_module_function_defaults_are_recovered
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_runtime_module_function_defaults.rb")
    File.write(path, module_function_defaults_source("trustmark-runtime"))
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), path)
    assert status.success?, output
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_signed_module_function_defaults_match_plain_ruby
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_signed_module_function.rb")
    File.write(path, signed_module_function_source("trustmark"))
    load path
    assert_equal "k", SignedNamedKeyword.tag
    assert_equal "z", SignedNamedKeyword.tag(label: "z")
    assert_equal 4, SignedNamedOptional.bump
    assert_equal 4, SignedBareOptional.bump
    assert_equal "k", SignedBareKeyword.tag
    assert_raises(Trustmark::PreconditionError) { SignedNamedKeyword.tag(label: "") }
    assert_raises(TypeError) { SignedNamedKeyword.tag(label: 1) }
    assert_raises(Trustmark::PreconditionError) { SignedNamedOptional.bump(-1) }
    assert_raises(TypeError) { SignedNamedOptional.bump("4") }
    assert_raises(TypeError) { SignedBareOptional.bump("4") }
    assert_raises(TypeError) { SignedBareKeyword.tag(label: 1) }
  ensure
    %i[SignedNamedKeyword SignedNamedOptional SignedBareOptional SignedBareKeyword].each do |name|
      Object.send(:remove_const, name) if Object.const_defined?(name)
    end
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_runtime_only_signed_module_function_defaults_match_plain_ruby
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_runtime_signed_module_function.rb")
    File.write(path, signed_module_function_source("trustmark-runtime"))
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), path)
    assert status.success?, output
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_module_function_redefinition_matches_plain_ruby_and_keeps_contracts
    dir = Dir.mktmpdir("trustmark-module-function-redefinition")
    plain_path = File.join(dir, "plain.rb")
    File.write(plain_path, module_function_redefinition_source(nil, false))
    plain = run_module_function_redefinition(plain_path)
    assert_equal ["ok", ["first", 2]], plain.fetch("optional_unsigned").fetch("module_default")
    assert_equal ["ok", ["second", 3]], plain.fetch("optional_unsigned").fetch("instance_default")
    assert_equal ["public", "public"], plain.fetch("optional_unsigned").fetch("visibility")
    assert_equal ["private", "public"], plain.fetch("explicit_module_function").fetch("visibility")

    %w[trustmark trustmark-runtime].each do |library|
      [false, true].each do |enabled|
        path = File.join(dir, "#{library}-#{enabled}.rb")
        File.write(path, module_function_redefinition_source(library, enabled))
        actual = run_module_function_redefinition(path)
        if enabled
          assert_equal expected_checked_module_function_redefinition(plain), actual, "#{library} checks enabled"
        else
          assert_equal plain, actual, "#{library} checks disabled"
        end
      end
    end
  ensure
    FileUtils.remove_entry(dir) if dir && File.directory?(dir)
  end

  def test_class_eval_string_keeps_declared_singleton_contracts
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_class_eval_singleton.rb")
    File.write(path, class_eval_singleton_source("trustmark"))
    load path
    assert_equal 2, ClassEvalSelfContract.inc(2)
    assert_raises(Trustmark::PreconditionError) { ClassEvalSelfContract.inc(-1) }
    assert_equal 2, ClassEvalEigenContract.twice(2)
    assert_raises(Trustmark::PreconditionError) { ClassEvalEigenContract.twice(-1) }
    assert_equal 2, ClassEvalSignedSelf.inc(2)
    assert_raises(Trustmark::PreconditionError) { ClassEvalSignedSelf.inc(-1) }
    assert_raises(TypeError) { ClassEvalSignedSelf.inc("2") }
  ensure
    %i[ClassEvalSelfContract ClassEvalEigenContract ClassEvalSignedSelf].each do |name|
      Object.send(:remove_const, name) if Object.const_defined?(name)
    end
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_runtime_only_class_eval_string_keeps_declared_singleton_contracts
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_runtime_class_eval_singleton.rb")
    File.write(path, class_eval_singleton_source("trustmark-runtime"))
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), path)
    assert status.success?, output
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_eval_strings_keep_caller_locals_and_lexical_constants_when_checks_are_enabled
    dir = Dir.mktmpdir("trustmark")
    path = File.join(dir, "trustmark_eval_scope.rb")
    File.write(path, <<~'RUBY')
      require ENV.fetch("TRUSTMARK_ENTRY")
      Trustmark.enable! if ENV["TRUSTMARK_ENTRY"] == "trustmark-runtime"

      module EvalScopeOuter
        LIMIT = 5
        MethodShape = :outer_shadow

        class Foo
          extend Trustmark

          def self.local_max
            limit = 7
            class_eval("define_method(:max) { limit }", __FILE__, __LINE__)
          end

          def self.local_min
            limit = 3
            module_eval("define_method(:min) { limit }", __FILE__, __LINE__)
          end

          def self.outer_limit_class = class_eval("LIMIT", __FILE__, __LINE__)
          def self.outer_limit_module = module_eval("LIMIT", __FILE__, __LINE__)
          def self.shadowed_constant_class = class_eval("MethodShape", __FILE__, __LINE__)
          def self.shadowed_constant_module = module_eval("MethodShape", __FILE__, __LINE__)

          contract { requires { |x| x > 0 } }
          class_eval("def self.bonus(x) = x + LIMIT", __FILE__, __LINE__ + 1)
        end
      end

      def check(label, expected, actual)
        return if expected == actual

        raise "#{label}: expected #{expected.inspect}, got #{actual.inspect}"
      end

      foo = EvalScopeOuter::Foo
      foo.local_max
      check("class_eval caller local", 7, foo.new.max)
      foo.local_min
      check("module_eval caller local", 3, foo.new.min)
      check("class_eval lexical constant", 5, foo.outer_limit_class)
      check("module_eval lexical constant", 5, foo.outer_limit_module)
      check("class_eval shadowed constant", :outer_shadow, foo.shadowed_constant_class)
      check("module_eval shadowed constant", :outer_shadow, foo.shadowed_constant_module)
      check("named eval lexical constant", 7, foo.bonus(2))
      begin
        foo.bonus(-1)
        raise "expected precondition failure"
      rescue Trustmark::PreconditionError
      end
    RUBY

    %w[trustmark trustmark-runtime].each do |entry|
      output, status = Open3.capture2e(
        { "TRUSTMARK_ENTRY" => entry },
        RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), path
      )
      assert status.success?, "#{entry}: #{output}"
    end
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_pending_contract_rejects_singleton_methods_from_file_less_eval_strings
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_file_less_eval_singletons.rb")
    File.write(path, file_less_eval_singleton_source("trustmark"))
    load path
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_runtime_only_pending_contract_rejects_singleton_methods_from_file_less_eval_strings
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_runtime_file_less_eval_singletons.rb")
    File.write(path, file_less_eval_singleton_source("trustmark-runtime"))
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), path)
    assert status.success?, output
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_named_eval_string_declaring_singleton_contract_loads_beside_instance_def
    klass = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
      def call(x) = x
    end
    assert_equal 2, klass.call(2)
    assert_raises(Trustmark::PreconditionError) { klass.call(-1) }

    other = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      module_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
      def call(x) = x
    end
    assert_equal 3, other.call(3)
    assert_raises(Trustmark::PreconditionError) { other.call(-1) }
  end

  def test_named_eval_string_with_escapes_and_interpolation_keeps_singleton_contracts
    escaped = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      class_eval("def self.call(x)\n  x\nend", __FILE__, __LINE__ + 1)
    end
    assert_equal 2, escaped.call(2)
    assert_raises(Trustmark::PreconditionError) { escaped.call(-1) }

    limit = 0
    interpolated = Class.new do
      extend Trustmark
      class_eval(<<~RUBY, __FILE__, __LINE__ + 1)
        contract { requires { |x| x > #{limit} } }
        def self.call(x) = x
      RUBY
    end
    assert_equal 3, interpolated.call(3)
    assert_raises(Trustmark::PreconditionError) { interpolated.call(-1) }

    frozen = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      class_eval("def self.call(x) = x".freeze, __FILE__, __LINE__ + 1)
    end
    assert_equal 4, frozen.call(4)
    assert_raises(Trustmark::PreconditionError) { frozen.call(-1) }
  end

  def test_named_eval_string_with_concatenated_literal_parts_keeps_singleton_contracts
    adjacent = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      class_eval("def self." "call(x) = x", __FILE__, __LINE__ + 1)
    end
    assert_equal 5, adjacent.call(5)
    assert_raises(Trustmark::PreconditionError) { adjacent.call(-1) }

    added = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      class_eval("def self." + "call(x) = x", __FILE__, __LINE__ + 1)
    end
    assert_equal 6, added.call(6)
    assert_raises(Trustmark::PreconditionError) { added.call(-1) }

    with_empty_operand = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      class_eval("def self.call(x) = x" + "", __FILE__, __LINE__ + 1)
    end
    assert_equal 7, with_empty_operand.call(7)
    assert_raises(Trustmark::PreconditionError) { with_empty_operand.call(-1) }

    with_empty_prefix = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      class_eval("" + "def self.call(x) = x", __FILE__, __LINE__ + 1)
    end
    assert_equal 8, with_empty_prefix.call(8)
    assert_raises(Trustmark::PreconditionError) { with_empty_prefix.call(-1) }

    with_adjacent_empty = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      class_eval("def self." "" "call(x) = x", __FILE__, __LINE__ + 1)
    end
    assert_equal 9, with_adjacent_empty.call(9)
    assert_raises(Trustmark::PreconditionError) { with_adjacent_empty.call(-1) }
  end

  def test_named_eval_string_from_local_variable_keeps_singleton_contracts
    klass = Class.new do
      extend Trustmark
      source = <<~RUBY
        contract { requires { |x| x > 0 } }
        def self.call(x) = x
      RUBY
      class_eval(source, __FILE__, __LINE__ + 1)
    end
    assert_equal 2, klass.call(2)
    assert_raises(Trustmark::PreconditionError) { klass.call(-1) }

    other = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      body = "def self.call(x) = x"
      module_eval(body, __FILE__, __LINE__ + 1)
    end
    assert_equal 3, other.call(3)
    assert_raises(Trustmark::PreconditionError) { other.call(-1) }
  end

  def test_named_eval_string_from_ambiguous_or_computed_source_raises_declaration_error
    assert_raises(Trustmark::DeclarationError) do
      ambiguous = "def self.call(x) = x"
      ambiguous = "def self.call(x) = x + 1"
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(ambiguous, __FILE__, __LINE__ + 1)
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      parts = ["def self.call(x) = x"]
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(parts.join, __FILE__, __LINE__ + 1)
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      name = "call"
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(<<~RUBY, __FILE__, __LINE__ + 1)
          def self.#{name}(x) = x
        RUBY
      end
    end
  end

  def test_named_eval_string_with_interpolated_declaration_form_raises_declaration_error
    assert_raises(Trustmark::DeclarationError) do
      part = "trustmark_eval_source"
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(<<~RUBY, __FILE__, __LINE__ + 1)
          def self.#{part}(x) = x
        RUBY
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      receiver = "self"
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(<<~RUBY, __FILE__, __LINE__ + 1)
          def #{receiver}.call(x) = x
        RUBY
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      target = "self"
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(<<~RUBY, __FILE__, __LINE__ + 1)
          class << #{target}
            def call(x) = x
          end
        RUBY
      end
    end
  end

  def test_named_eval_string_rejects_pending_singleton_when_any_sibling_eval_is_unverifiable
    name = "call"
    source = "def self.#{name}(x) = x"
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(source, __FILE__, __LINE__ + 1); false && class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
      end
    end
  end

  def test_pending_contract_rejects_generated_singleton_aliases_in_eval_strings
    method_alias_source = "if false\n  def self.to_s(x) = x\nend\nclass << self\n  alias_method :call, :to_s\nend"
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(method_alias_source, __FILE__, __LINE__ + 1)
      end
    end

    keyword_alias_source = "if false\n  def self.to_s(x) = x\nend\nclass << self\n  alias call to_s\nend"
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(keyword_alias_source, __FILE__, __LINE__ + 1)
      end
    end

    decoy_alias_source = <<~RUBY
      if false
        def self.call(x) = x
      end
      class << self
        alias call to_s
      end
    RUBY
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(decoy_alias_source, __FILE__, __LINE__ + 1)
      end
    end
  end

  def test_pending_contract_rejects_generated_singletons_in_resolvable_eval_strings
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval("define_singleton_method(:call) { |x| x }", __FILE__, __LINE__ + 1)
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      tag = "call"
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(<<~RUBY, __FILE__, __LINE__ + 1)
          define_singleton_method(:#{tag}) { |x| x }
        RUBY
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      generated = "define_singleton_method(:call) { |x| x }"
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(generated, __FILE__, __LINE__ + 1)
      end
    end
  end

  def test_resolvable_named_eval_strings_keep_singleton_contracts_in_full_gem
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_resolvable_eval_singletons.rb")
    File.write(path, resolvable_eval_singleton_source("trustmark"))
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), path)
    assert status.success?, output
    assert_equal "ok", output.lines.last.to_s.strip, output
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_runtime_only_resolvable_named_eval_strings_keep_singleton_contracts
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_runtime_resolvable_eval_singletons.rb")
    File.write(path, resolvable_eval_singleton_source("trustmark-runtime"))
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), path)
    assert status.success?, output
    assert_includes output, "ok"
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  HEREDOC_DECOY_LINE = __LINE__ + 2
  HEREDOC_DECOY = <<~RUBY
    class << self
      define_method(:call) { |x| x }
    end
  RUBY

  def test_named_eval_string_reported_inside_unrelated_heredoc_rejects_generated_singleton_method
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval("class << self; define_method(:call) { |x| x }; end", __FILE__, HEREDOC_DECOY_LINE)
      end
    end
  end

  def test_named_eval_string_with_plain_singleton_def_raises_declaration_error
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        singleton_class.class_eval("def call(x) = x", __FILE__, __LINE__ + 1)
      end
    end
  end

  def test_same_line_generated_singleton_method_raises_declaration_error_beside_def
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval("class << self; define_method(:call) { |x| x }; end"); def self.call(x) = x
      end
    end
  end

  def test_named_eval_string_pointing_at_incompatible_source_file_raises_declaration_error
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_incompatible_eval_source.rb")
    File.write(path, "# encoding: utf-16le\ndef unrelated = 1\n")
    error = assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval("def self.call(x) = x", path, 3)
      end
    end
    assert_includes error.message, "does not support singleton methods"
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_named_eval_string_pointing_at_binary_source_file_raises_declaration_error
    dir = Dir.mktmpdir("trustmark")
    invalid = File.join(dir, "trustmark_invalid_utf8_source.rb")
    File.binwrite(invalid, "# encoding: utf-8\n# \xFF\xFE invalid bytes\n")
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval("def self.call(x) = x", invalid, 3)
      end
    end

    utf16 = File.join(dir, "trustmark_utf16_source.rb")
    File.binwrite(utf16, "\xFF\xFE".b + "def unrelated = 1\n".encode("UTF-16LE").b)
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval("def self.call(x) = x", utf16, 3)
      end
    end
  ensure
    FileUtils.remove_entry(dir) if dir && File.directory?(dir)
  end

  def test_named_eval_string_inside_eval_chunk_raises_declaration_error
    tag = "call"
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        instance_eval(%Q{class_eval("def self.\#{tag}(x) = x", __FILE__, __LINE__ + 1)})
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        instance_eval(%Q{class_eval { def self.call(x) = x }})
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        module_eval(%Q{class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)})
      end
    end
  end

  def test_named_eval_declaration_loads_through_eval_require_and_load
    dir = Dir.mktmpdir("trustmark")
    required_path = File.join(dir, "trustmark_eval_required.rb")
    loaded_path = File.join(dir, "trustmark_eval_loaded.rb")
    File.write(required_path, <<~RUBY)
      class TrustmarkEvalRequireRegression
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
      end
    RUBY
    File.write(loaded_path, <<~RUBY)
      class TrustmarkEvalLoadRegression
        extend Trustmark
        contract { requires { |x| x > 0 } }
        module_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
      end
    RUBY

    eval("require #{required_path.inspect}")
    assert_equal 2, TrustmarkEvalRequireRegression.call(2)
    assert_raises(Trustmark::PreconditionError) { TrustmarkEvalRequireRegression.call(-1) }

    eval("load #{loaded_path.inspect}")
    assert_equal 3, TrustmarkEvalLoadRegression.call(3)
    assert_raises(Trustmark::PreconditionError) { TrustmarkEvalLoadRegression.call(-1) }
  ensure
    Object.send(:remove_const, :TrustmarkEvalRequireRegression) if Object.const_defined?(:TrustmarkEvalRequireRegression)
    Object.send(:remove_const, :TrustmarkEvalLoadRegression) if Object.const_defined?(:TrustmarkEvalLoadRegression)
    FileUtils.remove_entry(dir) if dir && File.directory?(dir)
  end

  def test_named_eval_string_rejects_nested_raw_eval_singleton_definition
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(<<~RUBY, __FILE__, __LINE__ + 1)
          if false
            def self.call(x) = x + 100
          end
          eval("def self.call(x) = x", binding, __FILE__, __LINE__)
        RUBY
      end
    end
  end

  def test_named_eval_string_inside_class_eval_block_loads_and_enforces
    klass = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      class_eval do
        class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
      end
    end

    assert_equal 2, klass.call(2)
    assert_raises(Trustmark::PreconditionError) { klass.call(-1) }
  end

  def test_named_eval_string_inside_module_eval_block_loads_and_enforces
    plain_class = Module.new
    class_string = plain_class.module_eval do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
      end
    end
    assert_equal 2, class_string.call(2)
    assert_raises(Trustmark::PreconditionError) { class_string.call(-1) }

    plain_module = Module.new
    module_string = plain_module.module_eval do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        module_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
      end
    end
    assert_equal 3, module_string.call(3)
    assert_raises(Trustmark::PreconditionError) { module_string.call(-1) }
  end

  def test_named_eval_string_with_parenthesized_arguments_loads_and_enforces
    klass = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      class_eval(("def self.call(x) = x"), (__FILE__), __LINE__ + 1)
    end

    assert_equal 2, klass.call(2)
    assert_raises(Trustmark::PreconditionError) { klass.call(-1) }
  end

  def test_named_eval_string_inside_instance_eval_block_loads_and_enforces
    plain = Module.new
    klass = plain.instance_eval do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
      end
    end

    assert_equal 2, klass.call(2)
    assert_raises(Trustmark::PreconditionError) { klass.call(-1) }
  end

  def test_plain_class_eval_block_allows_named_eval_string_but_string_spoof_rejects
    plain = Module.new
    klass = plain.class_eval do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
      end
    end
    assert_equal 2, klass.call(2)
    assert_raises(Trustmark::PreconditionError) { klass.call(-1) }

    dir = Dir.mktmpdir("trustmark")
    real = File.join(dir, "trustmark_plain_spoof_source.rb")
    File.write(real, <<~RUBY)
      # line 1
      # line 2
      class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
    RUBY
    target = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
    end
    holder = Class.new
    holder.const_set(:TARGET, target)
    spoof = %Q{TARGET.singleton_class.class_eval("def call(x) = x", #{real.inspect}, 3)}

    assert_raises(Trustmark::DeclarationError) do
      holder.class_eval(spoof, real, 3)
    end
  ensure
    FileUtils.remove_entry(dir) if dir && File.directory?(dir)
  end

  def test_named_eval_strings_work_after_errors_and_isolate_threads_and_fibers
    assert_raises(RuntimeError) do
      Class.new do
        extend Trustmark
        class_eval("raise 'eval boom'")
      end
    end

    assert_raises(RuntimeError) do
      Class.new do
        extend Trustmark
        class_eval { raise "block boom" }
      end
    end

    klass = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
    end
    assert_equal 2, klass.call(2)

    started = Queue.new
    release = Queue.new
    $trustmark_eval_test_started = started
    $trustmark_eval_test_release = release
    thread = Thread.new do
      begin
        Class.new do
          extend Trustmark
          class_eval("$trustmark_eval_test_started << true; $trustmark_eval_test_release.pop; raise 'thread boom'")
        end
      rescue RuntimeError
        :ok
      end
    end
    started.pop
    other_thread_klass = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
    end
    assert_equal 3, other_thread_klass.call(3)
    release << true
    assert_equal :ok, thread.value

    fiber = Fiber.new do
      begin
        Class.new do
          extend Trustmark
          class_eval("Fiber.yield; raise 'fiber boom'")
        end
      rescue RuntimeError
        :ok
      end
    end
    fiber.resume
    other_fiber_klass = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
    end
    assert_equal 4, other_fiber_klass.call(4)
    assert_equal :ok, fiber.resume
  ensure
    $trustmark_eval_test_release << true if $trustmark_eval_test_release
    $trustmark_eval_test_started = nil
    $trustmark_eval_test_release = nil
  end

  def test_nested_file_less_class_eval_spoof_claims_outer_source_and_raises
    dir = Dir.mktmpdir("trustmark")
    real = File.join(dir, "trustmark_spoof_source.rb")
    File.write(real, <<~RUBY)
      # line 1
      # line 2
      class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
    RUBY
    spoof = %Q{singleton_class.class_eval("def call(x) = x", #{real.inspect}, 3)}

    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(spoof, real, 3)
      end
    end
  ensure
    FileUtils.remove_entry(dir) if dir && File.directory?(dir)
  end

  def test_file_less_eval_strings_reject_nested_eval_singleton_definitions
    assert_raises(Trustmark::DeclarationError) do
      eval(<<~RUBY)
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
        end
      RUBY
    end

    assert_raises(Trustmark::DeclarationError) do
      eval(<<~'RUBY')
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          singleton_class.class_eval("def call(x) = x", __FILE__, __LINE__ + 1)
        end
      RUBY
    end
  end

  def test_file_less_script_class_eval_block_loads_but_string_raises
    lib = File.expand_path("../lib", __dir__)
    block_output, block_status = Open3.capture2e(RbConfig.ruby, "-I", lib, "-e", <<~'RUBY')
      require "trustmark"
      klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval { def self.inc(x) = x }
      end
      raise "expected value" unless klass.inc(2) == 2
      begin
        klass.inc(-1)
        raise "expected precondition failure"
      rescue Trustmark::PreconditionError
      end
    RUBY
    assert block_status.success?, block_output

    string_output, string_status = Open3.capture2e(RbConfig.ruby, "-I", lib, "-e", <<~'RUBY')
      require "trustmark"
      begin
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
        end
        warn "LOADED"
        exit 1
      rescue Trustmark::DeclarationError
        exit 0
      end
    RUBY
    assert string_status.success?, string_output

    indented_output, indented_status = Open3.capture2e(RbConfig.ruby, "-I", lib, "-e", <<~'RUBY')
      require "trustmark"
      def reject(label)
        yield
        raise "#{label}: loaded"
      rescue Trustmark::DeclarationError
      end
      reject("indented string") do
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          class_eval(<<-EVAL, __FILE__, __LINE__ + 1)
            def self.call(x) = x
          EVAL
        end
      end
      reject("indented singleton string") do
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          singleton_class.class_eval(<<-EVAL, __FILE__, __LINE__ + 1)
            def call(x) = x
          EVAL
        end
      end
    RUBY
    assert indented_status.success?, indented_output
  end

  def test_stdin_script_class_eval_and_module_eval_blocks_load_but_strings_raise
    lib = File.expand_path("../lib", __dir__)
    script = <<~'RUBY'
      require "trustmark"

      def reject(label)
        yield
        warn "#{label}: loaded"
        exit 1
      rescue Trustmark::DeclarationError
      end

      def define_inc
        def self.inc(x) = x
      end

      define_method(:define_inc_dm) do
        def self.inc(x) = x
      end

      def original_inc_alias
        def self.inc(x) = x
      end
      alias inc_alias original_inc_alias

      def inc_via_method_call
        def self.inc(x) = x
      end

      def inc_via_nested
        def self.inc(x) = x
      end

      def eval_via_public_send(klass, eval_method, source)
        klass.public_send(eval_method, source, __FILE__, __LINE__)
      end

      block_klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval { def self.inc(x) = x }
      end
      module_klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        module_eval { def self.inc(x) = x }
      end
      helper_block_klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval { define_inc }
      end
      helper_proc_klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(&proc { define_inc })
      end
      helper_module_proc_klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        module_eval(&proc { define_inc })
      end
      dm_helper_proc = proc do
        contract { requires { |x| x > 0 } }
        define_inc_dm
      end
      dm_helper_proc_klass = Class.new do
        extend Trustmark
        class_eval(&dm_helper_proc)
      end
      dm_helper_module_proc = proc do
        contract { requires { |x| x > 0 } }
        define_inc_dm
      end
      dm_helper_module_klass = Module.new do
        extend Trustmark
        module_eval(&dm_helper_module_proc)
      end
      alias_inline_klass = Class.new do
        extend Trustmark
        class_eval do
          contract { requires { |x| x > 0 } }
          inc_alias
        end
      end
      alias_proc = proc do
        contract { requires { |x| x > 0 } }
        inc_alias
      end
      alias_proc_module_klass = Module.new do
        extend Trustmark
        module_eval(&alias_proc)
      end
      method_call_helper_proc = proc do
        contract { requires { |x| x > 0 } }
        method(:inc_via_method_call).call
      end
      method_call_helper_klass = Class.new do
        extend Trustmark
        class_eval(&method_call_helper_proc)
      end
      method_call_helper_module_proc = proc do
        contract { requires { |x| x > 0 } }
        method(:inc_via_method_call).call
      end
      method_call_helper_module_klass = Module.new do
        extend Trustmark
        module_eval(&method_call_helper_module_proc)
      end
      nested_inline_klass = Class.new do
        extend Trustmark
        class_eval do
          contract { requires { |x| x > 0 } }
          [1].each { inc_via_nested }
        end
      end
      nested_inline_module_klass = Module.new do
        extend Trustmark
        module_eval do
          contract { requires { |x| x > 0 } }
          [1].each { inc_via_nested }
        end
      end
      wrapped_block_klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        public_send(:class_eval) { def self.inc(x) = x }
      end
      proc_klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(&proc { def self.inc(x) = x })
      end
      eval_proc = eval("proc { def self.inc(x) = x }", binding, __FILE__, __LINE__)
      eval_proc_klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
      end
      eval_proc_klass.class_eval(&eval_proc)

      flat_proc = proc { def self.inc(x) = x }
      flat_proc_klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(&flat_proc)
      end
      flat_module_proc = proc { def self.inc(x) = x }
      flat_module_klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        module_eval(&flat_module_proc)
      end
      flat_eval_proc = eval("proc { def self.inc(x) = x }", binding, __FILE__, __LINE__)
      flat_eval_proc_klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(&flat_eval_proc)
      end
      multiline_block_klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval do
          def self.inc(x) = x
        end
      end
      multiline_proc = proc do
        def self.inc(x) = x
      end
      multiline_proc_klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(&multiline_proc)
      end
      multiline_eval_proc = eval("proc do\n  def self.inc(x) = x\nend", binding, __FILE__, __LINE__)
      multiline_eval_proc_klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(&multiline_eval_proc)
      end

      pending_eval_proc = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        captured = eval("proc { def self.inc(x) = x }", binding, __FILE__, __LINE__)
        class_eval(&captured)
      end

      rescue_then_pending_eval_proc = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        begin
          raise "rescued before declaration"
        rescue RuntimeError
        end
        captured = eval("proc { def self.inc(x) = x }", binding, __FILE__, __LINE__)
        class_eval(&captured)
      end

      thread_klass = Thread.new do
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          captured = eval("proc { def self.inc(x) = x }", binding, __FILE__, __LINE__)
          class_eval(&captured)
        end
      end.value

      fiber_klass = Fiber.new do
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          captured = eval("proc { def self.inc(x) = x }", binding, __FILE__, __LINE__)
          class_eval(&captured)
        end
      end.resume

      suspended_classes = [
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          fiber = Fiber.new { 1.times { Fiber.yield } }
          fiber.resume
        end,
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          Enumerator.new { |yielder| yielder << 1 }.next
        end
      ]

      nested_klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 5 } }
        begin
          Class.new do
            extend Trustmark
            contract { requires { |x| x > 0 } }
            class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
          end
        rescue Trustmark::DeclarationError
        end
        class_eval { def self.call(x) = x }
      end

      reject("class_eval string") do
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          class_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
        end
      end
      reject("module_eval string") do
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          module_eval("def self.call(x) = x", __FILE__, __LINE__ + 1)
        end
      end
      reject("public_send class_eval string") do
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          public_send(:class_eval, "def self.call(x) = x", __FILE__, __LINE__)
        end
      end
      reject("send module_eval string") do
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          send(:module_eval, "def self.call(x) = x", __FILE__, __LINE__)
        end
      end
      reject("helper public_send class_eval string") do
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          eval_via_public_send(self, :class_eval, "def self.call(x) = x")
        end
      end
      reject("helper public_send module_eval string") do
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          eval_via_public_send(self, :module_eval, "def self.call(x) = x")
        end
      end

      [block_klass, module_klass, helper_block_klass, helper_proc_klass, helper_module_proc_klass, dm_helper_proc_klass, dm_helper_module_klass, alias_inline_klass, alias_proc_module_klass, method_call_helper_klass, method_call_helper_module_klass, nested_inline_klass, nested_inline_module_klass, wrapped_block_klass, proc_klass, eval_proc_klass, flat_proc_klass, flat_module_klass, flat_eval_proc_klass, multiline_block_klass, multiline_proc_klass, multiline_eval_proc_klass, pending_eval_proc, rescue_then_pending_eval_proc, thread_klass, fiber_klass].each do |klass|
        raise "wrong return" unless klass.inc(2) == 2
        begin
          klass.inc(-1)
          raise "missing precondition"
        rescue Trustmark::PreconditionError
        end
      end
      raise "wrong nested return" unless nested_klass.call(6) == 6
      begin
        nested_klass.call(1)
        raise "missing nested precondition"
      rescue Trustmark::PreconditionError
      end
      raise "tracepoint leak" unless ObjectSpace.each_object(TracePoint).none?(&:enabled?)
      puts "OK"
    RUBY
    output, status = Open3.capture2e(RbConfig.ruby, "-I", lib, "-", stdin_data: script)
    assert status.success?, output
    assert_includes output, "OK"
  end

  def test_file_less_script_method_bracket_helper_call_is_rejected_on_ruby_33
    lib = File.expand_path("../lib", __dir__)
    { "class_eval" => "Class", "module_eval" => "Module" }.each do |eval_method, container|
      script = <<~RUBY
        require "trustmark"

        def define_inc
          def self.inc(x) = x
        end

        helper = proc do
          contract { requires { |x| x > 0 } }
          method(:define_inc)[]
        end

        begin
          klass = #{container}.new do
            extend Trustmark
            #{eval_method}(&helper)
          end
          raise "wrong return" unless klass.inc(2) == 2
          begin
            klass.inc(-1)
            raise "missing precondition"
          rescue Trustmark::PreconditionError
          end
          puts "LOADED"
        rescue Trustmark::DeclarationError
          puts "REJECTED"
        end
      RUBY
      expected = RUBY_VERSION.start_with?("3.3.") ? "REJECTED" : "LOADED"

      output, status = Open3.capture2e(RbConfig.ruby, "-I", lib, "-", stdin_data: script)
      assert status.success?, output
      assert_includes output, expected

      one_line = script.lines.map(&:strip).reject(&:empty?).join("; ")
      refute_includes one_line, "\n"
      output, status = Open3.capture2e(RbConfig.ruby, "-I", lib, "-e", one_line)
      assert status.success?, output
      assert_includes output, expected

      path = File.join(Dir.mktmpdir("trustmark"), "file_less_bracket_helper.rb")
      File.write(path, script)
      output, status = Open3.capture2e(RbConfig.ruby, "-I", lib, path)
      assert status.success?, output
      assert_includes output, "LOADED"
    end
  end

  def test_file_less_script_instance_method_bind_call_helper_is_rejected_on_ruby_33
    lib = File.expand_path("../lib", __dir__)
    { "class_eval" => "Class", "module_eval" => "Module" }.each do |eval_method, container|
      script = <<~RUBY
        require "trustmark"

        def define_inc
          def self.inc(x) = x
        end

        helper = proc do
          contract { requires { |x| x > 0 } }
          Object.instance_method(:define_inc).bind_call(self)
        end

        begin
          klass = #{container}.new do
            extend Trustmark
            #{eval_method}(&helper)
          end
          raise "wrong return" unless klass.inc(2) == 2
          begin
            klass.inc(-1)
            raise "missing precondition"
          rescue Trustmark::PreconditionError
          end
          puts "LOADED"
        rescue Trustmark::DeclarationError
          puts "REJECTED"
        end
      RUBY
      expected = RUBY_VERSION.start_with?("3.3.") ? "REJECTED" : "LOADED"

      output, status = Open3.capture2e(RbConfig.ruby, "-I", lib, "-", stdin_data: script)
      assert status.success?, output
      assert_includes output, expected

      one_line = script.lines.map(&:strip).reject(&:empty?).join("; ")
      refute_includes one_line, "\n"
      output, status = Open3.capture2e(RbConfig.ruby, "-I", lib, "-e", one_line)
      assert status.success?, output
      assert_includes output, expected

      path = File.join(Dir.mktmpdir("trustmark"), "file_less_bind_call_helper.rb")
      File.write(path, script)
      output, status = Open3.capture2e(RbConfig.ruby, "-I", lib, path)
      assert status.success?, output
      assert_includes output, "LOADED"
    end
  end

  def test_one_line_file_less_script_rejects_eval_strings_but_keeps_class_eval_block
    lib = File.expand_path("../lib", __dir__)
    script = [
      'require "trustmark"',
      'reject = lambda do |label, &block| begin; block.call; warn "#{label}: loaded"; exit 1; rescue Trustmark::DeclarationError; end end',
      'reject.call("class_eval") do Class.new do extend Trustmark; contract { requires { |x| x > 0 } }; class_eval("def self.call(x) = x", __FILE__, __LINE__); end end',
      'reject.call("module_eval") do Class.new do extend Trustmark; contract { requires { |x| x > 0 } }; module_eval("def self.call(x) = x", __FILE__, __LINE__); end end',
      'reject.call("singleton class_eval") do Class.new do extend Trustmark; contract { requires { |x| x > 0 } }; singleton_class.class_eval("def call(x) = x", __FILE__, __LINE__); end end',
      'reject.call("wrapped self class_eval") do Class.new do extend Trustmark; contract { requires { |x| x > 0 } }; class_eval("class << self; def call(x) = x; end", __FILE__, __LINE__); end end',
      'reject.call("wrapped proc class_eval") do Class.new do extend Trustmark; contract { requires { |x| x > 0 } }; class_eval("proc { def self.call(x) = x }.call", __FILE__, __LINE__); end end',
      'klass = Class.new do extend Trustmark; contract { requires { |x| x > 0 } }; class_eval { def self.inc(x) = x }; end',
      'proc_block = proc { def self.inc(x) = x }',
      'proc_klass = Class.new do extend Trustmark; contract { requires { |x| x > 0 } }; class_eval(&proc_block); end',
      'def define_inc_helper; def self.inc_helper(x) = x; end',
      'Object.send(:public, :define_inc_helper)',
      'def wrapper_helper; define_inc_helper; end',
      'helper_proc = proc { define_inc_helper }',
      'helper_proc_klass = Class.new do extend Trustmark; contract { requires { |x| x > 0 } }; class_eval(&helper_proc); end',
      'send_helper_proc = proc { send(:define_inc_helper) }',
      'send_helper_klass = Class.new do extend Trustmark; contract { requires { |x| x > 0 } }; class_eval(&send_helper_proc); end',
      'public_send_helper_proc = proc { public_send(:define_inc_helper) }',
      'public_send_helper_klass = Class.new do extend Trustmark; contract { requires { |x| x > 0 } }; class_eval(&public_send_helper_proc); end',
      'wrapped_helper_proc = proc { wrapper_helper }',
      'wrapped_helper_klass = Class.new do extend Trustmark; contract { requires { |x| x > 0 } }; class_eval(&wrapped_helper_proc); end',
      'Object.define_method(:define_inc_dm) do def self.inc(x) = x end',
      'dm_helper_proc = proc { define_inc_dm }',
      'dm_helper_klass = Class.new do extend Trustmark; contract { requires { |x| x > 0 } }; class_eval(&dm_helper_proc); end',
      'module EvalHelperHost; define_method(:define_inc_mod) do def self.inc(x) = x end; end',
      'dm_module_helper_proc = proc { define_inc_mod }',
      'dm_module_helper_klass = Module.new do extend Trustmark; extend EvalHelperHost; contract { requires { |x| x > 0 } }; module_eval(&dm_module_helper_proc); end',
      'Object.define_method(:original_inc_alias) do def self.inc(x) = x end',
      'Object.send(:alias_method, :inc_alias, :original_inc_alias)',
      'alias_helper_proc = proc { inc_alias }',
      'alias_helper_klass = Module.new do extend Trustmark; contract { requires { |x| x > 0 } }; module_eval(&alias_helper_proc); end',
      'method_call_helper_proc = proc { method(:define_inc_dm).call }',
      'method_call_helper_klass = Class.new do extend Trustmark; contract { requires { |x| x > 0 } }; class_eval(&method_call_helper_proc); end',
      'nested_helper_proc = proc { [1].each { define_inc_dm } }',
      'nested_helper_klass = Module.new do extend Trustmark; contract { requires { |x| x > 0 } }; module_eval(&nested_helper_proc); end',
      'singleton_klass = Class.new do extend Trustmark; contract { requires { |x| x > 0 } }; singleton_class.class_eval { def call(x) = x }; end',
      'raise "wrong return" unless klass.inc(2) == 2',
      'raise "wrong proc return" unless proc_klass.inc(2) == 2',
      'raise "wrong helper proc return" unless helper_proc_klass.inc_helper(2) == 2',
      'raise "wrong send helper return" unless send_helper_klass.inc_helper(2) == 2',
      'raise "wrong public send helper return" unless public_send_helper_klass.inc_helper(2) == 2',
      'raise "wrong wrapped helper return" unless wrapped_helper_klass.inc_helper(2) == 2',
      'raise "wrong dm helper return" unless dm_helper_klass.inc(2) == 2',
      'raise "wrong dm module helper return" unless dm_module_helper_klass.inc(2) == 2',
      'raise "wrong alias helper return" unless alias_helper_klass.inc(2) == 2',
      'raise "wrong method call helper return" unless method_call_helper_klass.inc(2) == 2',
      'raise "wrong nested helper return" unless nested_helper_klass.inc(2) == 2',
      'raise "wrong singleton return" unless singleton_klass.call(2) == 2',
      'begin; klass.inc(-1); raise "missing precondition"; rescue Trustmark::PreconditionError; end',
      'begin; proc_klass.inc(-1); raise "missing proc precondition"; rescue Trustmark::PreconditionError; end',
      'begin; helper_proc_klass.inc_helper(-1); raise "missing helper precondition"; rescue Trustmark::PreconditionError; end',
      'begin; send_helper_klass.inc_helper(-1); raise "missing send helper precondition"; rescue Trustmark::PreconditionError; end',
      'begin; public_send_helper_klass.inc_helper(-1); raise "missing public send helper precondition"; rescue Trustmark::PreconditionError; end',
      'begin; wrapped_helper_klass.inc_helper(-1); raise "missing wrapped helper precondition"; rescue Trustmark::PreconditionError; end',
      'begin; dm_helper_klass.inc(-1); raise "missing dm helper precondition"; rescue Trustmark::PreconditionError; end',
      'begin; dm_module_helper_klass.inc(-1); raise "missing dm module helper precondition"; rescue Trustmark::PreconditionError; end',
      'begin; alias_helper_klass.inc(-1); raise "missing alias helper precondition"; rescue Trustmark::PreconditionError; end',
      'begin; method_call_helper_klass.inc(-1); raise "missing method call helper precondition"; rescue Trustmark::PreconditionError; end',
      'begin; nested_helper_klass.inc(-1); raise "missing nested helper precondition"; rescue Trustmark::PreconditionError; end',
      'begin; singleton_klass.call(-1); raise "missing singleton precondition"; rescue Trustmark::PreconditionError; end',
      'puts "OK"'
    ].join("; ")
    refute_includes script, "\n"
    output, status = Open3.capture2e(RbConfig.ruby, "-I", lib, "-e", script)
    assert status.success?, output
    assert_includes output, "OK"
  end

  def test_file_less_scripts_reject_strings_that_carry_their_own_contract_and_singleton_declaration
    lib = File.expand_path("../lib", __dir__)
    %w[trustmark trustmark-runtime].each do |library|
      enable = library == "trustmark-runtime" ? "Trustmark.enable!\n" : ""
      %w[class_eval module_eval].each do |eval_method|
        script = <<~RUBY
          require "#{library}"
          #{enable}begin
            Class.new do
              extend Trustmark
              #{eval_method}("contract { requires { |x| x > 0 } }; def self.call(x) = x", __FILE__, __LINE__)
            end
          rescue Trustmark::DeclarationError
            puts "OK"
          else
            abort "loaded"
          end
        RUBY
        output, status = Open3.capture2e(RbConfig.ruby, "-I", lib, "-", stdin_data: script)
        assert status.success?, output
        assert_includes output, "OK"

        enable_one_line = library == "trustmark-runtime" ? " Trustmark.enable!;" : ""
        one_line = "require \"#{library}\";#{enable_one_line} begin; Class.new do extend Trustmark; #{eval_method}(\"contract { requires { |x| x > 0 } }; def self.call(x) = x\", __FILE__, __LINE__); end; rescue Trustmark::DeclarationError; puts \"OK\"; else; raise \"loaded\"; end"
        output, status = Open3.capture2e(RbConfig.ruby, "-I", lib, "-e", one_line)
        assert status.success?, output
        assert_includes output, "OK"
      end
    end
  end

  def test_file_less_proc_body_and_self_contained_eval_strings_with_nested_singleton_defs_raise
    lib = File.expand_path("../lib", __dir__)
    %w[trustmark trustmark-runtime].each do |library|
      enable = library == "trustmark-runtime" ? "Trustmark.enable!\n" : ""
      %w[class_eval module_eval].each do |eval_method|
        script = <<~RUBY
          require "#{library}"
          #{enable}begin
            body = proc do
              extend Trustmark
              contract { requires { |x| x > 0 } }
              #{eval_method}("[1].each { def self.call(x) = x }", __FILE__, __LINE__)
            end
            Class.new(&body)
          rescue Trustmark::DeclarationError
            puts "OK outer"
          else
            abort "loaded outer"
          end
          begin
            body = proc do
              extend Trustmark
              #{eval_method}("contract { requires { |x| x > 0 } }; [1].each { def self.call(x) = x }", __FILE__, __LINE__)
            end
            Class.new(&body)
          rescue Trustmark::DeclarationError
            puts "OK inner"
          else
            abort "loaded inner"
          end
        RUBY
        output, status = Open3.capture2e(RbConfig.ruby, "-I", lib, "-", stdin_data: script)
        assert status.success?, output
        assert_includes output, "OK outer"
        assert_includes output, "OK inner"

        one_line = <<~RUBY.lines.map(&:strip).reject(&:empty?).join("; ")
          require "#{library}"
          #{enable.strip}
          reject = lambda do |label, &block|
            begin
              block.call
            rescue Trustmark::DeclarationError
            else
              warn "\#{label}: loaded"
              exit 1
            end
          end
          reject.call("outer") do
            body = proc do
              extend Trustmark
              contract { requires { |x| x > 0 } }
              #{eval_method}("[1].each { def self.call(x) = x }", __FILE__, __LINE__)
            end
            Class.new(&body)
          end
          reject.call("inner") do
            body = proc do
              extend Trustmark
              #{eval_method}("contract { requires { |x| x > 0 } }; [1].each { def self.call(x) = x }", __FILE__, __LINE__)
            end
            Class.new(&body)
          end
          puts "OK"
        RUBY
        refute_includes one_line, "\n"
        output, status = Open3.capture2e(RbConfig.ruby, "-I", lib, "-e", one_line)
        assert status.success?, output
        assert_includes output, "OK"
      end
    end
  end

  def test_file_less_eval_strings_with_helpers_declaring_nested_singletons_raise
    lib = File.expand_path("../lib", __dir__)
    %w[trustmark trustmark-runtime].each do |library|
      enable = library == "trustmark-runtime" ? "Trustmark.enable!\n" : ""
      %w[class_eval module_eval].each do |eval_method|
        script = <<~RUBY
          require "#{library}"
          #{enable}body = proc do
            extend Trustmark
            #{eval_method}("def self.h; [1].each { def self.call(x) = x }; end; contract { requires { |x| x > 0 } }; [1].each { h }", __FILE__, __LINE__)
            h
          end
          begin
            Class.new(&body)
          rescue Trustmark::DeclarationError
            puts "OK static"
          else
            abort "loaded static"
          end
          body = proc do
            extend Trustmark
            #{eval_method}("def self.h; [1].each { def self.call(x) = x }; end; contract { requires { |x| x > 0 } }; [1].each { h }", __FILE__, __LINE__ - 1)
          end
          begin
            Class.new(&body)
          rescue Trustmark::DeclarationError
            puts "OK offset"
          else
            abort "loaded offset"
          end
          SRC = "def self.h; [1].each { def self.call(x) = x }; end; contract { requires { |x| x > 0 } }; [1].each { wrapper }"
          def wrapper
            h
          end
          body = proc do
            extend Trustmark
            #{eval_method}(SRC, __FILE__, __LINE__)
          end
          begin
            Class.new(&body)
          rescue Trustmark::DeclarationError
            puts "OK wrapper"
          else
            abort "loaded wrapper"
          end
        RUBY
        output, status = Open3.capture2e(RbConfig.ruby, "-I", lib, "-", stdin_data: script)
        assert status.success?, output
        assert_includes output, "OK static"
        assert_includes output, "OK offset"
        assert_includes output, "OK wrapper"
      end
    end
  end

  def test_one_line_file_less_eval_string_helper_declaring_nested_singleton_raises
    lib = File.expand_path("../lib", __dir__)
    script = [
      'require "trustmark-runtime"',
      "Trustmark.enable!",
      'reject = lambda do |label, &block| begin; block.call; warn "#{label}: loaded"; exit 1; rescue Trustmark::DeclarationError; end end',
      'reject.call("class_eval helper") do body = proc do extend Trustmark; class_eval("def self.h; [1].each { def self.call(x) = x }; end; contract { requires { |x| x > 0 } }; [1].each { h }", __FILE__, __LINE__); h; end; Class.new(&body); end',
      'reject.call("module_eval helper") do body = proc do extend Trustmark; module_eval("def self.h; [1].each { def self.call(x) = x }; end; contract { requires { |x| x > 0 } }; [1].each { h }", __FILE__, __LINE__); h; end; Class.new(&body); end',
      'puts "OK"'
    ].join("; ")
    refute_includes script, "\n"
    output, status = Open3.capture2e(RbConfig.ruby, "-I", lib, "-e", script)
    assert status.success?, output
    assert_includes output, "OK"
  end

  def test_named_eval_string_with_singleton_decoys_and_plain_singleton_def_raises_declaration_error
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        singleton_class.class_eval(<<~EVAL, __FILE__, __LINE__ + 1)
          if false
            def self.call(x) = x
          end
          def call(x) = x
        EVAL
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        singleton_class.class_eval(<<~EVAL, __FILE__, __LINE__ + 1)
          class Decoy
            def self.call(x) = x
          end
          def call(x) = x
        EVAL
      end
    end
  end

  def test_named_eval_string_ignores_nested_class_singleton_decoy_beside_singleton_def
    klass = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      class_eval(<<~EVAL, __FILE__, __LINE__ + 1)
        class Decoy
          def self.call(x) = x
        end
        def self.call(x) = x
      EVAL
    end
    assert_equal 3, klass.call(3)
    assert_raises(Trustmark::PreconditionError) { klass.call(-1) }
  end

  def test_self_referential_eval_source_assignments_raise_declaration_error
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        source = "def self.call(x) = x"
        source = source
        class_eval(source, __FILE__, __LINE__ + 1)
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        source = "def self.call(x) = x"
        source = source + ""
        class_eval(source, __FILE__, __LINE__ + 1)
      end
    end
  end

  def test_self_referential_constant_eval_source_assignment_raises_declaration_error
    previous_verbose = $VERBOSE
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_self_referential_eval_constant.rb")
    File.write(path, <<~RUBY)
      class TrustmarkSelfRefEvalContract
        extend Trustmark
        contract { requires { |x| x > 0 } }
        SOURCE = "def self.call(x) = x"
        SOURCE = SOURCE
        class_eval(SOURCE, __FILE__, __LINE__ + 1)
      end
    RUBY
    $VERBOSE = nil
    assert_raises(Trustmark::DeclarationError) { load path }
  ensure
    $VERBOSE = previous_verbose
    Object.send(:remove_const, :TrustmarkSelfRefEvalContract) if Object.const_defined?(:TrustmarkSelfRefEvalContract)
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_block_local_eval_source_assignment_does_not_shadow_singleton_method_source
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        def self.src = "def call(x) = x"
        [1].each { src = "def self.call(x) = x" }
        contract { requires { |x| x > 0 } }
        singleton_class.class_eval(src, __FILE__, __LINE__ + 1)
      end
    end
  end

  def test_mutated_or_retained_eval_source_assignments_raise_declaration_error
    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        source = "def self.call(x) = x".dup
        source << "\n"
        class_eval(source, __FILE__, __LINE__ + 1)
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        source = "def self.call(x) = x"
        holder = [source]
        holder.clear
        class_eval(source, __FILE__, __LINE__ + 1)
      end
    end

    safe = Class.new do
      extend Trustmark
      contract { requires { |x| x > 0 } }
      source = "def self.call(x) = x".dup
      source.freeze
      source.dup
      class_eval(source, __FILE__, __LINE__ + 1)
    end
    assert_equal 2, safe.call(2)
    assert_raises(Trustmark::PreconditionError) { safe.call(0) }
  end

  def test_loop_reassigned_or_mutated_eval_source_raises_declaration_error
    assert_raises(Trustmark::DeclarationError) do
      source = "def self.call(x) = x"
      index = 0
      while index < 2
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          singleton_class.class_eval(source, __FILE__, __LINE__ + 1)
        end
        source = "def call(x) = x"
        index += 1
      end
    end

    assert_raises(Trustmark::DeclarationError) do
      source = "def self.call(x) = x".dup
      index = 0
      while index < 2
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          singleton_class.class_eval(source, __FILE__, __LINE__ + 1)
        end
        source.replace("def call(x) = x")
        index += 1
      end
    end
  end

  def test_constant_eval_source_mutated_by_helper_method_raises_declaration_error
    previous_verbose = $VERBOSE
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_helper_mutation_eval_constant.rb")
    File.write(path, <<~RUBY)
      class TrustmarkHelperMutationEvalContract
        extend Trustmark
        SOURCE = "def self.call(x) = x".dup
        def self.mutate = SOURCE.replace("def call(x) = x")
        contract { requires { |x| x > 0 } }
        mutate
        singleton_class.class_eval(SOURCE, __FILE__, __LINE__ + 1)
      end
    RUBY
    $VERBOSE = nil
    assert_raises(Trustmark::DeclarationError) { load path }
  ensure
    $VERBOSE = previous_verbose
    Object.send(:remove_const, :TrustmarkHelperMutationEvalContract) if Object.const_defined?(:TrustmarkHelperMutationEvalContract)
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_conditional_eval_source_assignment_does_not_resolve_method_parameter
    name = "call"
    builder = Object.new
    builder.define_singleton_method(:build) do |source|
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        source = "def self.call(x) = x" if false
        singleton_class.class_eval(source, __FILE__, __LINE__ + 1)
      end
    end
    assert_raises(Trustmark::DeclarationError) { builder.build("def #{name}(x) = x") }
  end

  def test_block_parameter_shadowing_does_not_resolve_eval_source
    assert_raises(Trustmark::DeclarationError) do
      name = "call"
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        source = "def self.call(x) = x"
        ["def #{name}(x) = x"].each do |source|
          singleton_class.class_eval(source, __FILE__, __LINE__ + 1)
        end
      end
    end
  end

  def test_lambda_parameter_shadowing_does_not_resolve_eval_source
    assert_raises(Trustmark::DeclarationError) do
      name = "call"
      Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        source = "def self.call(x) = x"
        ->(source) { singleton_class.class_eval(source, __FILE__, __LINE__ + 1) }.call("def #{name}(x) = x")
      end
    end
  end

  def test_named_eval_string_with_nested_literal_tokens_keeps_singleton_contracts
    quoted = Class.new do
      extend Trustmark
      class_eval("contract { requires { |x| x > #{:"foo".length} } }\ndef self.call(x) = x", __FILE__, __LINE__ + 1)
    end
    assert_equal 4, quoted.call(4)
    assert_raises(Trustmark::PreconditionError) { quoted.call(2) }

    words = Class.new do
      extend Trustmark
      class_eval("contract { requires { |x| x > #{%w[a b].length - 2} } }\ndef self.call(x) = x", __FILE__, __LINE__ + 1)
    end
    assert_equal 1, words.call(1)
    assert_raises(Trustmark::PreconditionError) { words.call(0) }

    symbols = Class.new do
      extend Trustmark
      class_eval("contract { requires { |x| x > #{%s(bar).to_s.length + %i[a b].length + %W[a b].length + %I[a b].length - 9} } }\ndef self.call(x) = x", __FILE__, __LINE__ + 1)
    end
    assert_equal 1, symbols.call(1)
    assert_raises(Trustmark::PreconditionError) { symbols.call(0) }

    xstring = Class.new do
      extend Trustmark
      class_eval("contract { requires { |x| x > #{false ? `true`.length : 0} } }\ndef self.call(x) = x", __FILE__, __LINE__ + 1)
    end
    assert_equal 1, xstring.call(1)
    assert_raises(Trustmark::PreconditionError) { xstring.call(0) }

    percent_xstring = Class.new do
      extend Trustmark
      class_eval("contract { requires { |x| x > #{false ? %x{true}.length : 0} } }\ndef self.call(x) = x", __FILE__, __LINE__ + 1)
    end
    assert_equal 1, percent_xstring.call(1)
    assert_raises(Trustmark::PreconditionError) { percent_xstring.call(0) }

    pair = Class.new do
      extend Trustmark
      class_eval("contract { requires { |x| x > 0 }; pair = [:\"foo\", 1] }\ndef self.call(x) = x", __FILE__, __LINE__ + 1)
    end
    assert_equal 1, pair.call(1)
    assert_raises(Trustmark::PreconditionError) { pair.call(0) }
  end

  def test_named_eval_string_with_same_line_concatenated_heredocs_keeps_singleton_contracts
    klass = Class.new do
      extend Trustmark
      class_eval(<<~PART_A + <<~PART_B, __FILE__, __LINE__ + 1)
        contract { requires { |x| x > 0 } }
      PART_A
        def self.call(x) = x
      PART_B
    end
    assert_equal 2, klass.call(2)
    assert_raises(Trustmark::PreconditionError) { klass.call(-1) }
  end

  def test_class_method_and_singleton_class_method
    klass = Class.new do
      extend Trustmark
      contract do
        ensures { |x, result| result == x + 1 }
      end
      def self.inc(x)
        x + 1
      end

      class << self
        contract do
          ensures { |x, result| result == x * 2 }
        end
        def twice(x)
          x * 2
        end
      end
    end
    assert_equal 3, klass.inc(2)
    assert_equal 8, klass.twice(4)
    klass.define_singleton_method(:twice) { |x| x }
    assert_raises(Trustmark::PostconditionError) { klass.twice(4) }
  end

  def test_eigenclass_extend_supports_a_class_method_contract
    klass = Class.new do
      class << self
        extend Trustmark
        contract do
          requires { |x| x > 0 }
        end
        def only(x) = x
      end
    end
    assert_equal 2, klass.only(2)
    assert_raises(Trustmark::PreconditionError) { klass.only(0) }
  end

  def test_signed_shapes_in_both_orders_before_and_after_the_first_call
    each_signed_shape do |klass, invoke, bad_contract, bad_type, expected|
      assert_equal expected, invoke.call(klass)
      assert_raises(Trustmark::PreconditionError) { bad_contract.call(klass) }
      assert_raises(TypeError) { bad_type.call(klass) }
      assert_equal expected, invoke.call(klass)
      assert_raises(Trustmark::PreconditionError) { bad_contract.call(klass) }
      assert_raises(TypeError) { bad_type.call(klass) }
    end
  end

  def test_pending_contract_on_an_alias_recovers_the_original_defaults
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_alias_defaults.rb")
    File.write(path, alias_defaults_source("trustmark"))
    load path
    assert_equal 1, AliasDefaultPositional.new.plus
    assert_equal "k", AliasDefaultKeyword.new.tagged
    assert_equal 2, AliasDefaultClass.bump
  ensure
    %i[AliasDefaultPositional AliasDefaultKeyword AliasDefaultClass].each do |name|
      Object.send(:remove_const, name) if Object.const_defined?(name)
    end
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_runtime_only_pending_contract_on_an_alias_recovers_the_original_defaults
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_runtime_alias_defaults.rb")
    File.write(path, alias_defaults_source("trustmark-runtime"))
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), path)
    assert status.success?, output
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def alias_defaults_source(library)
    enable = library == "trustmark-runtime" ? "Trustmark.enable!" : ""
    <<~RUBY
      require #{library.inspect}
      #{enable}
      class AliasDefaultPositional
        extend Trustmark
        def add(a = 1) = a
        contract { requires { |a| true } }
        alias plus add
      end
      class AliasDefaultKeyword
        extend Trustmark
        def tag(label: "k") = label
        contract { requires { |label:| true } }
        alias_method :tagged, :tag
      end
      class AliasDefaultClass
        extend Trustmark
        def self.inc(a = 2) = a
        contract { requires { |a| true } }
        class << self
          alias bump inc
        end
      end
      raise "positional" unless AliasDefaultPositional.new.plus == 1
      raise "keyword" unless AliasDefaultKeyword.new.tagged == "k"
      raise "class" unless AliasDefaultClass.bump == 2
    RUBY
  end

  def test_runtime_only_signed_shapes
    script = File.join(Dir.mktmpdir("trustmark"), "trustmark_runtime_shapes.rb")
    File.write(script, runtime_only_script)
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), script)
    assert status.success?, output
  ensure
    FileUtils.remove_entry(File.dirname(script)) if script && File.directory?(File.dirname(script))
  end

  def test_same_named_instance_and_class_contracts_survive_redefinition_alias_sig_and_visibility
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_same_name_contracts.rb")
    File.write(path, <<~RUBY)
      require "trustmark"
      require "sorbet-runtime"

      class TrustmarkSameName
        extend Trustmark
        extend T::Sig

        contract { requires { |x| x > 0 } }
        sig { params(x: Integer).returns(Integer) }
        def inc(x) = x + 1

        contract { requires { |x| x < 0 } }
        sig { params(x: Integer).returns(Integer) }
        def self.inc(x) = x - 1
      end

      class TrustmarkSameName
        def self.inc(x) = x - 100
        def inc(x) = x + 100
      end
    RUBY
    load path
    klass = TrustmarkSameName
    assert_equal(-105, klass.inc(-5))
    assert_raises(Trustmark::PreconditionError) { klass.inc(5) }
    assert_equal 105, klass.new.inc(5)
    assert_raises(Trustmark::PreconditionError) { klass.new.inc(-5) }
    assert_raises(TypeError) { klass.inc("x") }
    assert_raises(TypeError) { klass.new.inc("x") }

    klass.define_singleton_method(:inc) { |x| x - 50 }
    assert_equal(-54, klass.inc(-4))
    assert_raises(Trustmark::PreconditionError) { klass.inc(4) }

    klass.singleton_class.class_eval { alias twice inc }
    assert_equal(-53, klass.twice(-3))
    assert_raises(Trustmark::PreconditionError) { klass.twice(3) }

    klass.singleton_class.send(:private, :inc)
    assert klass.singleton_class.private_method_defined?(:inc)
    assert_raises(NoMethodError) { klass.inc(-1) }
    assert_equal(-51, klass.send(:inc, -1))
    assert_equal 102, klass.new.inc(2)
  ensure
    Object.send(:remove_const, :TrustmarkSameName) if Object.const_defined?(:TrustmarkSameName)
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_runtime_only_same_named_class_method_redefinition
    script = <<~'RUBY'
      require "trustmark/runtime"
      Trustmark.enable!
      klass = Class.new do
        extend Trustmark
        contract { requires { |x| x > 0 } }
        def inc(x) = x + 1
        contract { requires { |x| x < 0 } }
        def self.inc(x) = x - 1
      end
      klass.class_eval { def self.inc(x) = :redefined }
      raise unless klass.inc(-5) == :redefined
      begin
        klass.inc(5)
        raise "class contract skipped"
      rescue Trustmark::PreconditionError
      end
      klass.define_singleton_method(:inc) { |x| :again }
      raise unless klass.inc(-2) == :again
      raise unless klass.new.inc(2) == 3
    RUBY
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), "-e", script)
    assert status.success?, output
  end

  def test_interpolated_and_non_literal_defaults_are_rejected
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_interpolated_defaults.rb")
    {
      "string" => 'def greet(s = "#{PREFIX}-x") = s',
      "rand" => 'def greet(s = "#{rand}") = s',
      "symbol" => 'def greet(s = :"#{rand}") = s',
      "xstring" => "def greet(s = `echo hi`) = s",
      "regexp" => "def greet(s = /x/) = s"
    }.each do |label, definition|
      File.write(path, <<~RUBY)
        require "trustmark"
        class TrustmarkBadDefault#{label.capitalize}
          extend Trustmark
          contract { requires { |s| true } }
          #{definition}
        end
      RUBY
      error = assert_raises(Trustmark::DeclarationError, label) { load path }
      assert_match(/literal default/, error.message, label)
    end

    File.write(path, <<~RUBY)
      require "trustmark"
      class TrustmarkLiteralDefaults
        extend Trustmark
        contract { requires { |s, y| true } }
        def greet(s = "a\\"b", y = 2) = [s, y]
        def add x, y = 2
          x + y
        end
      end
    RUBY
    load path
    assert_equal ["a\"b", 2], TrustmarkLiteralDefaults.new.greet
    assert_equal 5, TrustmarkLiteralDefaults.new.add(3)
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
    %w[String Rand Symbol Xstring Regexp].each do |suffix|
      name = "TrustmarkBadDefault#{suffix}"
      Object.send(:remove_const, name) if Object.const_defined?(name)
    end
    Object.send(:remove_const, :TrustmarkLiteralDefaults) if Object.const_defined?(:TrustmarkLiteralDefaults)
  end

  def test_mixed_keyword_postcondition_predicate
    klass = Class.new do
      extend Trustmark
      contract do
        ensures { |a, b:, result:| result == a + b }
      end
      def add(a, b: 1) = a + b
    end
    assert_equal 4, klass.new.add(3)
    assert_raises(Trustmark::PostconditionError) do
      klass.class_eval { def add(a, b: 1) = a }
      klass.new.add(3)
    end
  end

  def test_predicate_signatures_are_checked_at_declaration
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_predicate_signatures.rb")
    File.write(path, predicate_signature_source("trustmark"))
    load path
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_runtime_only_predicate_signatures_are_checked_at_declaration
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_runtime_predicate_signatures.rb")
    File.write(path, predicate_signature_source("trustmark-runtime"))
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), path)
    assert status.success?, output
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_same_line_definitions_keep_their_own_defaults
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_same_line_defaults.rb")
    File.write(path, same_line_defaults_source("trustmark"))
    load path
    assert_equal [2, 2], SameLineClassAndInstance.m(2)
    assert_equal [2, 1], SameLineClassAndInstance.new.m(2)
    assert_equal [:left, 2, 2], SameLineSingletonMethods.left(2)
    assert_equal [:right, 2, 4], SameLineSingletonMethods.right(2)
    assert_equal [2, 2], SameLineSingletonAndInstance.m(2)
    assert_equal [2, 1], SameLineSingletonAndInstance.new.m(2)
    assert_equal [3, 1], SameLineAlias.new.plus(3)
    assert_equal [3, 2], SameLineAlias.bump(3)
    assert_equal [4, 1], SameLineNamedLeft.new.m(4)
    assert_equal [4, 2], SameLineNamedRight.new.m(4)
  ensure
    %i[SameLineClassAndInstance SameLineSingletonMethods SameLineSingletonAndInstance SameLineAlias SameLineNamedLeft SameLineNamedRight].each do |name|
      Object.send(:remove_const, name) if Object.const_defined?(name)
    end
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_runtime_only_same_line_definitions_keep_their_own_defaults
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_runtime_same_line_defaults.rb")
    File.write(path, same_line_defaults_source("trustmark-runtime"))
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), path)
    assert status.success?, output
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_verifier_reports_unsupported_shapes
    require "trustmark/verifier"
    checker = Trustmark::Verifier::Check.new
    {
      "mismatched_optional" => "def add(x, y = 1)\n  x + y\nend",
      "non_literal_default" => "def add(x = compute())\n  x + 1\nend",
      "rest" => "def add(*x)\n  1\nend",
      "keyrest" => "def add(**x)\n  1\nend",
      "external_receiver" => "def other.add(x)\n  x + 1\nend"
    }.each do |label, method|
      source = <<~RUBY
        class ShapeProof
          extend Trustmark
          contract do
            inputs x: Integer
            returns Integer
            ensures { |x, result| result >= x }
            pure
          end
          #{method}
        end
      RUBY
      result = checker.source(source).first
      assert_equal :unsupported, result.status, label
    end
  end

  def generated_singleton_source(library)
    enable = library == "trustmark-runtime" ? "Trustmark.enable!" : ""
    <<~RUBY
      require #{library.inspect}
      #{enable}
      class GeneratedSingletonContract
        extend Trustmark
        def self.helper(name) = define_singleton_method(name) { |x| x }
        contract { requires { |x| x > 0 } }
        helper :generated
        def real(x) = x
      end
    RUBY
  end

  def module_function_defaults_source(library)
    enable = library == "trustmark-runtime" ? "Trustmark.enable!" : ""
    <<~RUBY
      require #{library.inspect}
      #{enable}

      module ModuleFunctionNamedDefault
        extend Trustmark
        contract { requires { |x| x >= 0 } }
        def bump(x = 1) = x
        module_function :bump
      end

      module ModuleFunctionNamedKeyword
        extend Trustmark
        contract { requires { |label:| true } }
        def tag(label: "k") = label
        module_function :tag
      end

      module ModuleFunctionBareDefault
        extend Trustmark
        module_function
        contract { requires { |x| x >= 0 } }
        def bump(x = 1) = x
      end

      module ModuleFunctionBareKeyword
        extend Trustmark
        module_function
        contract { requires { |label:| true } }
        def tag(label: "k") = label
      end

      raise "named" unless ModuleFunctionNamedDefault.bump == 1
      raise "named keyword" unless ModuleFunctionNamedKeyword.tag == "k"
      raise "bare" unless ModuleFunctionBareDefault.bump == 1
      raise "bare keyword" unless ModuleFunctionBareKeyword.tag == "k"
    RUBY
  end

  def signed_module_function_source(library)
    enable = library == "trustmark-runtime" ? "Trustmark.enable!" : ""
    <<~RUBY
      require #{library.inspect}
      require "sorbet-runtime"
      #{enable}

      module SignedNamedKeyword
        extend Trustmark
        extend T::Sig
        sig { params(label: String).returns(String) }
        contract { requires { |label:| !label.empty? } }
        def tag(label: "k") = label
        module_function :tag
      end

      module SignedNamedOptional
        extend Trustmark
        extend T::Sig
        sig { params(x: Integer).returns(Integer) }
        contract { requires { |x| x > 0 } }
        def bump(x = 4) = x
        module_function :bump
      end

      module SignedBareOptional
        extend Trustmark
        extend T::Sig
        module_function
        sig { params(x: Integer).returns(Integer) }
        contract { requires { |x| x > 0 } }
        def bump(x = 4) = x
      end

      module SignedBareKeyword
        extend Trustmark
        extend T::Sig
        module_function
        sig { params(label: String).returns(String) }
        contract { requires { |label:| !label.empty? } }
        def tag(label: "k") = label
      end

      raise "named keyword" unless SignedNamedKeyword.tag == "k"
      raise "named optional" unless SignedNamedOptional.bump == 4
      raise "bare optional" unless SignedBareOptional.bump == 4
      raise "bare keyword" unless SignedBareKeyword.tag == "k"
      begin
        SignedNamedKeyword.tag(label: "")
        raise "contract skipped"
      rescue Trustmark::PreconditionError
      end
      begin
        SignedNamedKeyword.tag(label: 1)
        raise "sig skipped"
      rescue TypeError
      end
      begin
        SignedBareOptional.bump("4")
        raise "bare sig skipped"
      rescue TypeError
      end
      begin
        SignedBareKeyword.tag(label: 1)
        raise "bare keyword sig skipped"
      rescue TypeError
      end
    RUBY
  end

  def module_function_redefinition_source(library, enabled)
    setup = if library
      toggle = if library == "trustmark-runtime"
        enabled ? "Trustmark.enable!" : nil
      else
        enabled ? nil : "Trustmark.disable!"
      end
      ["require #{library.inspect}", toggle].compact.join("\n")
    else
      ""
    end
    active = library ? "true" : "false"
    <<~RUBY
      require "sorbet-runtime"
      require "json"
      #{setup}
      $trustmark_active = #{active}

      def outcome
        [:ok, yield]
      rescue StandardError => error
        [:error, error.class.name]
      end

      def visibility(mod)
        return :public if mod.public_method_defined?(:value)
        return :private if mod.private_method_defined?(:value)
        return :protected if mod.protected_method_defined?(:value)

        :missing
      end

      def snapshot(mod, signed: false)
        instance = -> { Object.new.extend(mod) }
        result = {
          module_default: outcome { mod.value },
          instance_default: outcome { instance.call.send(:value) },
          module_valid: outcome { mod.value(5) },
          instance_valid: outcome { instance.call.send(:value, 5) },
          module_invalid: outcome { mod.value(0) },
          instance_invalid: outcome { instance.call.send(:value, 0) },
          visibility: [visibility(mod).to_s, visibility(mod.singleton_class).to_s]
        }
        if signed
          result[:module_wrong_type] = outcome { mod.value("5") }
          result[:instance_wrong_type] = outcome { instance.call.send(:value, "5") }
        end
        result
      end

      def boundary_snapshot(mod, signed: false)
        instance = -> { Object.new.extend(mod) }
        result = {
          module_default: outcome { mod.value },
          module_small: outcome { mod.value(1) },
          module_large: outcome { mod.value(6) },
          module_invalid: outcome { mod.value(0) },
          instance_default: outcome { instance.call.send(:value) },
          instance_small: outcome { instance.call.send(:value, 1) },
          instance_large: outcome { instance.call.send(:value, 6) },
          instance_invalid: outcome { instance.call.send(:value, 0) },
          visibility: [visibility(mod).to_s, visibility(mod.singleton_class).to_s]
        }
        if signed
          result[:module_wrong_type] = outcome { mod.value("5") }
          result[:instance_wrong_type] = outcome { instance.call.send(:value, "5") }
        end
        result
      end

      module MFRReopenOptionalUnsigned
        if $trustmark_active
          extend Trustmark
          contract { requires { |x| x > 0 } }
        end
        def value(x = 2) = [:first, x]
        module_function :value
      end
      module MFRReopenOptionalUnsigned
        def value(x = 3) = [:second, x]
      end

      module MFRReopenOptionalSigned
        extend T::Sig
        if $trustmark_active
          extend Trustmark
          contract { requires { |x| x > 0 } }
        end
        sig { params(x: Integer).returns(T::Array[Symbol]) }
        def value(x = 2) = [:first, x]
        module_function :value
      end
      MFRReopenOptionalSigned.value
      Object.new.extend(MFRReopenOptionalSigned).send(:value)
      module MFRReopenOptionalSigned
        extend T::Sig
        sig { params(x: Integer).returns(T::Array[Symbol]) }
        def value(x = 3) = [:second, x]
      end

      module MFRReopenOptionalSignedTrustmarkFirst
        if $trustmark_active
          extend Trustmark
          contract { requires { |x| x > 0 } }
        end
        extend T::Sig
        sig { params(x: Integer).returns(T::Array[Symbol]) }
        def value(x = 2) = [:first, x]
        module_function :value
      end
      MFRReopenOptionalSignedTrustmarkFirst.value
      Object.new.extend(MFRReopenOptionalSignedTrustmarkFirst).send(:value)
      module MFRReopenOptionalSignedTrustmarkFirst
        extend T::Sig
        sig { params(x: Integer).returns(T::Array[Symbol]) }
        def value(x = 3) = [:second, x]
      end

      module MFRReopenRequiredUnsigned
        if $trustmark_active
          extend Trustmark
          contract { requires { |x| x > 0 } }
        end
        def value(x) = [:first, x]
        module_function :value
      end
      module MFRReopenRequiredUnsigned
        def value(x) = [:second, x]
      end

      module MFRReopenRequiredSigned
        if $trustmark_active
          extend Trustmark
        end
        extend T::Sig
        if $trustmark_active
          contract { requires { |x| x > 0 } }
        end
        sig { params(x: Integer).returns(T::Array[Symbol]) }
        def value(x) = [:first, x]
        module_function :value
      end
      MFRReopenRequiredSigned.value(2)
      Object.new.extend(MFRReopenRequiredSigned).send(:value, 2)
      module MFRReopenRequiredSigned
        extend T::Sig
        sig { params(x: Integer).returns(T::Array[Symbol]) }
        def value(x) = [:second, x]
      end

      module MFRInitialNamedUnsigned
        if $trustmark_active
          extend Trustmark
          contract { requires { |x| x > 0 } }
        end
        def value(x = 4) = [:initial, x]
        module_function :value
      end

      module MFRInitialNamedSigned
        extend T::Sig
        if $trustmark_active
          extend Trustmark
          contract { requires { |x| x > 0 } }
        end
        sig { params(x: Integer).returns(T::Array[Symbol]) }
        def value(x = 4) = [:initial, x]
        module_function :value
      end

      module MFRInitialBareUnsigned
        if $trustmark_active
          extend Trustmark
          contract { requires { |x| x > 0 } }
        end
        module_function
        def value(x = 4) = [:initial, x]
      end

      module MFRInitialBareSigned
        extend T::Sig
        if $trustmark_active
          extend Trustmark
          contract { requires { |x| x > 0 } }
        end
        module_function
        sig { params(x: Integer).returns(T::Array[Symbol]) }
        def value(x = 4) = [:initial, x]
      end

      module MFRNewContract
        if $trustmark_active
          extend Trustmark
          contract { requires { |x| x > 0 } }
        end
        def value(x = 2) = [:first, x]
        module_function :value
      end
      module MFRNewContract
        if $trustmark_active
          contract { requires { |x| x > 5 } }
        end
        def value(x = 3) = [:second, x]
      end

      module MFRExplicit
        if $trustmark_active
          extend Trustmark
          contract { requires { |x| x > 0 } }
        end
        def value(x = 2) = [:first, x]
        module_function :value
      end
      module MFRExplicit
        def value(x = 3) = [:second, x]
        module_function :value
      end

      module MFRExplicitNew
        if $trustmark_active
          extend Trustmark
          contract { requires { |x| x > 0 } }
        end
        def value(x = 2) = [:first, x]
        module_function :value
      end
      module MFRExplicitNew
        if $trustmark_active
          contract { requires { |x| x > 5 } }
        end
        def value(x = 3) = [:second, x]
        module_function :value
      end

      result = {
        optional_unsigned: snapshot(MFRReopenOptionalUnsigned),
        optional_signed: snapshot(MFRReopenOptionalSigned, signed: true),
        optional_signed_trustmark_first: snapshot(MFRReopenOptionalSignedTrustmarkFirst, signed: true),
        required_unsigned: snapshot(MFRReopenRequiredUnsigned),
        required_signed: snapshot(MFRReopenRequiredSigned, signed: true),
        initial_named_unsigned: snapshot(MFRInitialNamedUnsigned),
        initial_named_signed: snapshot(MFRInitialNamedSigned, signed: true),
        initial_bare_unsigned: snapshot(MFRInitialBareUnsigned),
        initial_bare_signed: snapshot(MFRInitialBareSigned),
        new_contract: boundary_snapshot(MFRNewContract),
        explicit_module_function: snapshot(MFRExplicit),
        explicit_module_function_new_contract: boundary_snapshot(MFRExplicitNew)
      }
      print JSON.generate(result)
    RUBY
  end

  def expected_checked_module_function_redefinition(plain)
    expected = JSON.parse(JSON.generate(plain))
    precondition = ["error", "Trustmark::PreconditionError"]
    {
      "optional_unsigned" => %w[module_invalid instance_invalid],
      "optional_signed" => %w[module_invalid instance_invalid],
      "optional_signed_trustmark_first" => %w[module_invalid instance_invalid],
      "required_unsigned" => %w[module_invalid instance_invalid],
      "required_signed" => %w[module_invalid instance_invalid],
      "initial_named_unsigned" => %w[module_invalid instance_invalid],
      "initial_named_signed" => %w[module_invalid instance_invalid],
      "initial_bare_unsigned" => %w[module_invalid instance_invalid],
      "initial_bare_signed" => %w[module_invalid instance_invalid],
      "new_contract" => %w[module_invalid instance_default instance_small instance_invalid],
      "explicit_module_function" => %w[module_invalid instance_invalid],
      "explicit_module_function_new_contract" => %w[module_default module_small module_invalid instance_default instance_small instance_invalid]
    }.each do |scenario, fields|
      fields.each { |field| expected.fetch(scenario)[field] = precondition }
    end
    expected
  end

  def run_module_function_redefinition(path)
    output, error, status = Open3.capture3(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), path)
    assert status.success?, "#{output}\n#{error}"
    JSON.parse(output)
  end

  def file_less_eval_singleton_source(library)
    enable = library == "trustmark-runtime" ? "Trustmark.enable!" : ""
    <<~RUBY
      require #{library.inspect}
      require "sorbet-runtime"
      #{enable}

      def reject(label)
        yield
        raise "\#{label}: accepted"
      rescue Trustmark::DeclarationError => error
        raise "\#{label}: \#{error.message}" unless error.message.include?("does not support singleton methods")
      end

      reject("class_eval def self") do
        Class.new do
          extend Trustmark
          class_eval(<<~EVAL)
            contract { requires { |x| x > 0 } }
            def self.call(x) = x
          EVAL
        end
      end

      reject("class_eval singleton class") do
        Class.new do
          extend Trustmark
          class_eval(<<~EVAL)
            class << self
              contract { requires { |x| x > 0 } }
              def call(x) = x
            end
          EVAL
        end
      end

      reject("module_eval def self") do
        Class.new do
          extend Trustmark
          module_eval(<<~EVAL)
            contract { requires { |x| x > 0 } }
            def self.call(x) = x
          EVAL
        end
      end

      reject("block define_method") do
        Class.new do
          extend Trustmark
          class_eval do
            contract { requires { |x| x > 0 } }
            singleton_class.define_method(:call) { |x| x }
          end
        end
      end

      reject("block singleton class eval") do
        Class.new do
          extend Trustmark
          class_eval do
            contract { requires { |x| x > 0 } }
            singleton_class.class_eval { def call(x) = x }
          end
        end
      end

      reject("class_eval singleton define_method") do
        Class.new do
          extend Trustmark
          class_eval(<<~EVAL)
            class << self
              contract { requires { |x| x > 0 } }
              define_method(:call) { |x| x }
            end
          EVAL
        end
      end

      reject("class_eval singleton attr_reader") do
        Class.new do
          extend Trustmark
          class_eval(<<~EVAL)
            class << self
              contract { requires { |x| x > 0 } }
              attr_reader :call
            end
          EVAL
        end
      end

      reject("block singleton attr") do
        Class.new do
          extend Trustmark
          class_eval do
            contract { requires { |x| x > 0 } }
            singleton_class.attr :call
          end
        end
      end

      reject("named class_eval singleton attr") do
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          singleton_class.class_eval("attr :call", __FILE__, __LINE__ + 1)
        end
      end

      reject("signed class_eval def self") do
        Class.new do
          extend Trustmark
          extend T::Sig
          class_eval(<<~EVAL)
            sig { params(x: Integer).returns(Integer) }
            contract { requires { |x| x > 0 } }
            def self.call(x) = x
          EVAL
        end
      end

      reject("signed class_eval singleton class") do
        Class.new do
          extend Trustmark
          extend T::Sig
          class_eval(<<~EVAL)
            class << self
              extend T::Sig
              sig { params(x: Integer).returns(Integer) }
              contract { requires { |x| x > 0 } }
              def call(x) = x
            end
          EVAL
        end
      end

      klass = Class.new do
        extend Trustmark
        module_eval(<<~EVAL, __FILE__, __LINE__ + 1)
          contract { requires { |x| x > 0 } }
          def self.call(x) = x
        EVAL
      end
      raise "named module_eval" unless klass.call(2) == 2
      begin
        klass.call(-1)
        raise "named module_eval contract skipped"
      rescue Trustmark::PreconditionError
      end
    RUBY
  end

  def class_eval_singleton_source(library)
    enable = library == "trustmark-runtime" ? "Trustmark.enable!" : ""
    sorbet = library == "trustmark-runtime" ? "require \"sorbet-runtime\"" : "require \"sorbet-runtime\""
    <<~OUTER
      require #{library.inspect}
      #{sorbet}
      #{enable}

      class ClassEvalSelfContract
        extend Trustmark
        class_eval(<<~RUBY, __FILE__, __LINE__ + 1)
          contract { requires { |x| x > 0 } }
          def self.inc(x) = x
        RUBY
      end

      class ClassEvalEigenContract
        extend Trustmark
        class_eval(<<~RUBY, __FILE__, __LINE__ + 1)
          class << self
            contract { requires { |x| x > 0 } }
            def twice(x) = x
          end
        RUBY
      end

      class ClassEvalSignedSelf
        extend Trustmark
        extend T::Sig
        class_eval(<<~RUBY, __FILE__, __LINE__ + 1)
          sig { params(x: Integer).returns(Integer) }
          contract { requires { |x| x > 0 } }
          def self.inc(x) = x
        RUBY
      end

      raise "self" unless ClassEvalSelfContract.inc(2) == 2
      raise "eigen" unless ClassEvalEigenContract.twice(2) == 2
      raise "signed" unless ClassEvalSignedSelf.inc(2) == 2
      begin
        ClassEvalSelfContract.inc(-1)
        raise "self contract skipped"
      rescue Trustmark::PreconditionError
      end
      begin
        ClassEvalSignedSelf.inc("2")
        raise "sig skipped"
      rescue TypeError
      end
    OUTER
  end

  def resolvable_eval_singleton_source(library)
    enable = library == "trustmark-runtime" ? "Trustmark.enable!" : ""
    <<~OUTER
      require #{library.inspect}
      require "sorbet-runtime"
      #{enable}

      def reject(label)
        yield
        raise "\#{label}: accepted"
      rescue Trustmark::DeclarationError => error
        raise "\#{label}: \#{error.message}" unless error.message.include?("does not support singleton methods")
      end

      def assert_enforced(label, klass, expected)
        raise "\#{label}: result" unless klass.call(expected) == expected
        begin
          klass.call(-1)
          raise "\#{label}: contract skipped"
        rescue Trustmark::PreconditionError
        end
      end

      def escaped_case
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          class_eval("def self.call(x)\\n  x\\nend", __FILE__, __LINE__ + 1)
        end
      end
      assert_enforced("escaped", escaped_case, 2)

      def adjacent_literal_case
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          class_eval("def self." "call(x) = x", __FILE__, __LINE__ + 1)
        end
      end
      assert_enforced("adjacent literal", adjacent_literal_case, 8)

      def concatenated_literal_case
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          class_eval("def self." + "call(x) = x", __FILE__, __LINE__ + 1)
        end
      end
      assert_enforced("concatenated literal", concatenated_literal_case, 9)

      def interpolated_case
        limit = 0
        Class.new do
          extend Trustmark
          class_eval(<<~RUBY, __FILE__, __LINE__ + 1)
            contract { requires { |x| x > \#{limit} } }
            def self.call(x) = x
          RUBY
        end
      end
      assert_enforced("interpolated", interpolated_case, 3)

      def variable_case
        source = <<~RUBY
          contract { requires { |x| x > 0 } }
          def self.call(x) = x
        RUBY
        Class.new do
          extend Trustmark
          class_eval(source, __FILE__, __LINE__ + 1)
        end
      end
      assert_enforced("variable", variable_case, 4)

      def module_eval_variable_case
        source = "def self.call(x) = x"
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          module_eval(source, __FILE__, __LINE__ + 1)
        end
      end
      assert_enforced("module_eval variable", module_eval_variable_case, 5)

      class ResolvableEvalConstantContract
        SOURCE = "def self.call(x) = x".freeze
        extend Trustmark
        contract { requires { |x| x > 0 } }
        class_eval(SOURCE, __FILE__, __LINE__ + 1)
      end
      assert_enforced("constant", ResolvableEvalConstantContract, 6)

      TOP_SOURCE = "def self.call(x) = x"
      def top_constant_case
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          class_eval(::TOP_SOURCE, __FILE__, __LINE__ + 1)
        end
      end
      assert_enforced("top constant", top_constant_case, 7)

      reject("escaped generated") do
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          class_eval("define_singleton_method(:call) { |x| x }", __FILE__, __LINE__ + 1)
        end
      end

      reject("interpolated generated") do
        tag = "call"
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          class_eval(<<~RUBY, __FILE__, __LINE__ + 1)
            define_singleton_method(:\#{tag}) { |x| x }
          RUBY
        end
      end

      reject("variable generated") do
        generated = "define_singleton_method(:call) { |x| x }"
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          class_eval(generated, __FILE__, __LINE__ + 1)
        end
      end

      reject("module_eval escaped generated") do
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          module_eval("define_singleton_method(:call) { |x| x }", __FILE__, __LINE__ + 1)
        end
      end

      reject("ambiguous variable") do
        ambiguous = "def self.call(x) = x"
        ambiguous = "def self.call(x) = x + 1"
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          class_eval(ambiguous, __FILE__, __LINE__ + 1)
        end
      end

      reject("placeholder name") do
        part = "trustmark_eval_source"
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          class_eval(<<~RUBY, __FILE__, __LINE__ + 1)
            def self.\#{part}(x) = x
          RUBY
        end
      end

      reject("interpolated receiver") do
        receiver = "self"
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          class_eval(<<~RUBY, __FILE__, __LINE__ + 1)
            def \#{receiver}.call(x) = x
          RUBY
        end
      end

      reject("interpolated singleton class target") do
        target = "self"
        Class.new do
          extend Trustmark
          contract { requires { |x| x > 0 } }
          class_eval(<<~RUBY, __FILE__, __LINE__ + 1)
            class << \#{target}
              def call(x) = x
            end
          RUBY
        end
      end

      print "ok"
    OUTER
  end

  def predicate_signature_source(library)
    enable = library == "trustmark-runtime" ? "Trustmark.enable!" : ""
    <<~RUBY
      require #{library.inspect}
      #{enable}

      def accept(label)
        yield
      rescue Exception => error
        raise "\#{label}: \#{error.class}: \#{error.message}"
      end

      def reject(label)
        yield
        raise "\#{label}: accepted"
      rescue Trustmark::DeclarationError
      end

      accept("positional requires without keywords") do
        klass = Class.new do
          extend Trustmark
          contract { requires { |a| a == 1 } }
          def m(a) = a
        end
        raise klass.new.m(1).inspect unless klass.new.m(1) == 1
      end

      accept("positional result without keywords") do
        klass = Class.new do
          extend Trustmark
          contract { ensures { |a, result| result == a } }
          def m(a) = a
        end
        raise klass.new.m(1).inspect unless klass.new.m(1) == 1
      end

      reject("keyword requires without keywords") do
        Class.new do
          extend Trustmark
          contract { requires { |a:| a == 1 } }
          def m(a) = a
        end
      end

      reject("keyword result without keywords") do
        Class.new do
          extend Trustmark
          contract { ensures { |a:, result:| result == a } }
          def m(a) = a
        end
      end

      reject("mixed requires without keywords") do
        Class.new do
          extend Trustmark
          contract { requires { |a, result:| a == 1 } }
          def m(a) = a
        end
      end

      reject("mixed result without keywords") do
        Class.new do
          extend Trustmark
          contract { ensures { |a, result:| result > 0 } }
          def m(a) = a
        end
      end

      accept("positional requires with keywords") do
        klass = Class.new do
          extend Trustmark
          contract { requires { |a, b| a + b == 2 } }
          def m(a, b: 1) = a + b
        end
        raise klass.new.m(1).inspect unless klass.new.m(1) == 2
      end

      accept("positional result with keywords") do
        klass = Class.new do
          extend Trustmark
          contract { ensures { |a, b, result| result == a + b } }
          def m(a, b: 1) = a + b
        end
        raise klass.new.m(1).inspect unless klass.new.m(1) == 2
      end

      accept("keyword requires with keywords") do
        klass = Class.new do
          extend Trustmark
          contract { requires { |a:, b:| a + b == 2 } }
          def m(a:, b: 1) = a + b
        end
        raise klass.new.m(a: 1).inspect unless klass.new.m(a: 1) == 2
      end

      accept("keyword result with keywords") do
        klass = Class.new do
          extend Trustmark
          contract { ensures { |a:, b:, result:| result == a + b } }
          def m(a:, b: 1) = a + b
        end
        raise klass.new.m(a: 1).inspect unless klass.new.m(a: 1) == 2
      end

      accept("mixed requires with keywords") do
        klass = Class.new do
          extend Trustmark
          contract { requires { |a, b:| a + b == 2 } }
          def m(a, b: 1) = a + b
        end
        raise klass.new.m(1).inspect unless klass.new.m(1) == 2
      end

      accept("mixed result with keywords") do
        klass = Class.new do
          extend Trustmark
          contract { ensures { |a, b:, result:| result == a + b } }
          def m(a, b: 1) = a + b
        end
        raise klass.new.m(1).inspect unless klass.new.m(1) == 2
      end

      reject("keyword requires with the wrong names") do
        Class.new do
          extend Trustmark
          contract { requires { |a:| a == 1 } }
          def m(a, b: 1) = a + b
        end
      end

      reject("mixed result missing a method keyword") do
        Class.new do
          extend Trustmark
          contract { ensures { |a, result:| result > 0 } }
          def m(a, b: 1) = a + b
        end
      end
    RUBY
  end

  def same_line_defaults_source(library)
    enable = library == "trustmark-runtime" ? "Trustmark.enable!" : ""
    <<~RUBY
      require #{library.inspect}
      #{enable}

      class SameLineClassAndInstance
        extend Trustmark
        contract { requires { |a, b| true } }
        def self.m(a, b = 2) = [a, b]; def m(a, b = 1) = [a, b]
      end

      class SameLineSingletonMethods
        extend Trustmark
        class << self
          contract { requires { |a, b| true } }
          def left(a, b = 2) = [:left, a, b]; def right(a, b = 4) = [:right, a, b]
        end
      end

      class SameLineSingletonAndInstance
        extend Trustmark
        class << self; contract { requires { |a, b| true } }; def m(a, b = 2) = [a, b]; end; contract { requires { |a, b| true } }; def m(a, b = 1) = [a, b]
      end

      class SameLineAlias
        extend Trustmark
        class << self; def add(a, b = 2) = [a, b]; end; def add(a, b = 1) = [a, b]
        contract { requires { |a, b| true } }
        alias plus add
        class << self
          contract { requires { |a, b| true } }
          alias bump add
        end
      end

      raise "class" unless SameLineClassAndInstance.m(2) == [2, 2]
      raise "instance" unless SameLineClassAndInstance.new.m(2) == [2, 1]
      raise "left" unless SameLineSingletonMethods.left(2) == [:left, 2, 2]
      raise "right" unless SameLineSingletonMethods.right(2) == [:right, 2, 4]
      raise "singleton" unless SameLineSingletonAndInstance.m(2) == [2, 2]
      raise "singleton instance" unless SameLineSingletonAndInstance.new.m(2) == [2, 1]
      raise "alias" unless SameLineAlias.new.plus(3) == [3, 1]
      raise "alias class" unless SameLineAlias.bump(3) == [3, 2]

      class SameLineNamedLeft; extend Trustmark; contract { requires { |a, b| true } }; def m(a, b = 1) = [a, b]; end; class SameLineNamedRight; extend Trustmark; contract { requires { |a, b| true } }; def m(a, b = 2) = [a, b]; end
      raise "named left" unless SameLineNamedLeft.new.m(4) == [4, 1]
      raise "named right" unless SameLineNamedRight.new.m(4) == [4, 2]
    RUBY
  end

  private

  def each_signed_shape
    [true, false].product([true, false]).each do |trustmark_first, sig_first|
      yield load_signed(:optional, trustmark_first, sig_first),
        ->(klass) { klass.new.add(3) },
        ->(klass) { klass.new.add(-1) },
        ->(klass) { klass.new.add("3") },
        5
      yield load_signed(:keywords, trustmark_first, sig_first),
        ->(klass) { klass.new.label(name: "a") },
        ->(klass) { klass.new.label(name: "") },
        ->(klass) { klass.new.label(name: 1) },
        "a:1"
      yield load_signed(:class_method, trustmark_first, sig_first),
        ->(klass) { klass.inc(2) },
        ->(klass) { klass.inc(-1) },
        ->(klass) { klass.inc("2") },
        3
    end
  end

  def load_signed(shape, trustmark_first, sig_first)
    @signed_serial = (@signed_serial || 0) + 1
    name = "TrustmarkSigned#{shape}#{@signed_serial}"
    extends = if trustmark_first
      "extend Trustmark\n  extend T::Sig"
    else
      "extend T::Sig\n  extend Trustmark"
    end
    declaration = case shape
    when :optional
      ["sig { params(x: Integer, y: Integer).returns(Integer) }", "contract { requires { |x, y| x > 0 && y >= 0 } }", "def add(x, y = 2) = x + y"]
    when :keywords
      ["sig { params(name: String, count: Integer).returns(String) }", "contract { requires { |name, count| !name.empty? && count >= 0 } }", "def label(name:, count: 1) = \"\#{name}:\#{count}\""]
    else
      ["sig { params(x: Integer).returns(Integer) }", "contract { requires { |x| x > 0 } }", "def self.inc(x) = x + 1"]
    end
    ordered = sig_first ? [declaration[0], declaration[1], declaration[2]] : [declaration[1], declaration[0], declaration[2]]
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_signed_#{name}.rb")
    File.write(path, "class #{name}\n  #{extends}\n  #{ordered.join("\n  ")}\nend\n")
    load path
    (@signed_paths ||= []) << path
    Object.const_get(name)
  end

  def teardown
    Array(@signed_paths).each { |path| FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path)) }
  end

  def runtime_only_script
    <<~'RUBY'
      require "trustmark/runtime"
      require "sorbet-runtime"
      Trustmark.enable!

      [true, false].product([true, false]).each do |trustmark_first, sig_first|
        optional = Class.new do
          trustmark_first ? extend(Trustmark) : extend(T::Sig)
          trustmark_first ? extend(T::Sig) : extend(Trustmark)
          if sig_first
            sig { params(x: Integer, y: Integer).returns(Integer) }
            contract { requires { |x, y| x > 0 && y >= 0 } }
          else
            contract { requires { |x, y| x > 0 && y >= 0 } }
            sig { params(x: Integer, y: Integer).returns(Integer) }
          end
          def add(x, y = 2) = x + y
        end
        raise optional.new.add(3).inspect unless optional.new.add(3) == 5
        begin
          optional.new.add(-1)
          raise "optional contract skipped"
        rescue Trustmark::PreconditionError
        end
        begin
          optional.new.add("3")
          raise "optional sig skipped"
        rescue TypeError
        end
        raise optional.new.add(3).inspect unless optional.new.add(3) == 5

        keywords = Class.new do
          trustmark_first ? extend(Trustmark) : extend(T::Sig)
          trustmark_first ? extend(T::Sig) : extend(Trustmark)
          if sig_first
            sig { params(name: String, count: Integer).returns(String) }
            contract { requires { |name:, count:| !name.empty? && count >= 0 } }
          else
            contract { requires { |name:, count:| !name.empty? && count >= 0 } }
            sig { params(name: String, count: Integer).returns(String) }
          end
          def label(name:, count: 1) = "#{name}:#{count}"
        end
        raise keywords.new.label(name: "a").inspect unless keywords.new.label(name: "a") == "a:1"
        begin
          keywords.new.label(name: "")
          raise "keyword contract skipped"
        rescue Trustmark::PreconditionError
        end
        begin
          keywords.new.label(name: 1)
          raise "keyword sig skipped"
        rescue TypeError
        end

        klass = Class.new do
          trustmark_first ? extend(Trustmark) : extend(T::Sig)
          trustmark_first ? extend(T::Sig) : extend(Trustmark)
          if sig_first
            sig { params(x: Integer).returns(Integer) }
            contract { requires { |x| x > 0 } }
          else
            contract { requires { |x| x > 0 } }
            sig { params(x: Integer).returns(Integer) }
          end
          def self.inc(x) = x + 1
        end
        raise klass.inc(2).inspect unless klass.inc(2) == 3
        begin
          klass.inc(-1)
          raise "class method contract skipped"
        rescue Trustmark::PreconditionError
        end
        begin
          klass.inc("2")
          raise "class method sig skipped"
        rescue TypeError
        end
        raise klass.inc(2).inspect unless klass.inc(2) == 3
      end
    RUBY
  end
end
