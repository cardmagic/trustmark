# frozen_string_literal: true

require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"

class ExtendNonModuleTest < Minitest::Test
  CASES = {
    "object" => <<~RUBY,
      object = Object.new.extend(Trustmark)
      RESULT = [object.class.name, object.respond_to?(:contract), object.trustmark_enabled?]
    RUBY
    "struct" => <<~RUBY,
      point = Struct.new(:a).new(1).extend(Trustmark)
      RESULT = [point.a, point.respond_to?(:contract), point.trustmark_enabled?]
    RUBY
    "object_contract" => <<~RUBY,
      object = Object.new.extend(Trustmark)
      declared = object.contract { requires { |value| value > 0 } }
      RESULT = [declared, object.trustmark_enabled?]
    RUBY
    "frozen" => <<~RUBY
      frozen = Object.new.freeze
      begin
        frozen.extend(Trustmark)
        RESULT = :extended
      rescue FrozenError
        RESULT = :frozen
      end
    RUBY
  }.freeze

  INDIVIDUAL_OBJECT_CONTRACT_ERROR_CASE = <<~'RUBY'
    def capture
      [:ok, yield]
    rescue StandardError => error
      [:error, error.class.name, error.message]
    end

    required = Object.new.extend(Trustmark)
    required.contract { requires { |x| x > 0 } }
    required_result = capture do
      def required.double(x) = x * 2
    end

    defined = Object.new.extend(Trustmark)
    defined.contract { requires { |x| x > 0 } }
    defined_result = capture do
      defined.define_singleton_method(:double) { |x| x * 2 }
    end

    optional = Object.new.extend(Trustmark)
    optional.contract { requires { |x| x > 0 } }
    optional_result = capture do
      def optional.double(x = 1) = x * 2
    end

    optional_defined = Object.new.extend(Trustmark)
    optional_defined.contract { requires { |x| x > 0 } }
    optional_defined_result = capture do
      optional_defined.define_singleton_method(:double) { |x = 1| x * 2 }
    end

    anonymous_required_def = Struct.new(:a).new(1).extend(Trustmark)
    anonymous_required_def.contract { requires { |x| x > 0 } }
    anonymous_required_def_result = capture do
      def anonymous_required_def.shift(x) = x * 2
    end

    anonymous_required_defined = Struct.new(:a).new(1).extend(Trustmark)
    anonymous_required_defined.contract { requires { |x| x > 0 } }
    anonymous_required_defined_result = capture do
      anonymous_required_defined.define_singleton_method(:shift) { |x| x * 2 }
    end

    anonymous_optional_def = Struct.new(:a).new(2).extend(Trustmark)
    anonymous_optional_def.contract { requires { |x| x > 0 } }
    anonymous_optional_def_result = capture do
      def anonymous_optional_def.shift(x = 1) = x * 2
    end

    anonymous_optional_defined = Struct.new(:a).new(2).extend(Trustmark)
    anonymous_optional_defined.contract { requires { |x| x > 0 } }
    anonymous_optional_defined_result = capture do
      anonymous_optional_defined.define_singleton_method(:shift) { |x = 1| x * 2 }
    end

    Point = Struct.new(:a)
    named_struct = Point.new(1).extend(Trustmark)
    named_struct.contract { requires { |x| x > 0 } }
    named_struct_result = capture do
      named_struct.define_singleton_method(:shift) { |x| x * 2 }
    end

    uncontracted_defined = Object.new.extend(Trustmark)
    uncontracted_defined.define_singleton_method(:double) { |x| x * 2 }
    uncontracted_defined_result = capture do
      uncontracted_defined.double(3)
    end

    uncontracted_def = Object.new.extend(Trustmark)
    uncontracted_def_result = capture do
      def uncontracted_def.double(x) = x * 2
      uncontracted_def.double(4)
    end

    RESULT = [
      required_result,
      defined_result,
      optional_result,
      optional_defined_result,
      anonymous_required_def_result,
      anonymous_required_defined_result,
      anonymous_optional_def_result,
      anonymous_optional_defined_result,
      named_struct_result,
      uncontracted_defined_result,
      uncontracted_def_result
    ]
  RUBY

  INDIVIDUAL_OBJECT_CONTRACT_INERT_CASE = <<~'RUBY'
    def capture
      [:ok, yield]
    rescue StandardError => error
      [:error, error.class.name, error.message]
    end

    required = Object.new.extend(Trustmark)
    required.contract { raise "must not evaluate the contract" }
    required_result = capture do
      def required.double(x) = x * 2
      required.double(-1)
    end

    defined = Object.new.extend(Trustmark)
    defined.contract { raise "must not evaluate the contract" }
    defined_result = capture do
      defined.define_singleton_method(:double) { |x| x * 2 }
      defined.double(2)
    end

    optional = Object.new.extend(Trustmark)
    optional.contract { raise "must not evaluate the contract" }
    optional_result = capture do
      def optional.double(x = 1) = x * 2
      optional.double
    end

    optional_defined = Object.new.extend(Trustmark)
    optional_defined.contract { raise "must not evaluate the contract" }
    optional_defined_result = capture do
      optional_defined.define_singleton_method(:double) { |x = 1| x * 2 }
      optional_defined.double
    end

    required_struct = Struct.new(:a).new(1).extend(Trustmark)
    required_struct.contract { raise "must not evaluate the contract" }
    required_struct_result = capture do
      def required_struct.shift(x) = x * 2
      required_struct.shift(3)
    end

    defined_struct = Struct.new(:a).new(1).extend(Trustmark)
    defined_struct.contract { raise "must not evaluate the contract" }
    defined_struct_result = capture do
      defined_struct.define_singleton_method(:shift) { |x| x * 2 }
      defined_struct.shift(3)
    end

    optional_struct = Struct.new(:a).new(2).extend(Trustmark)
    optional_struct.contract { raise "must not evaluate the contract" }
    optional_struct_result = capture do
      def optional_struct.shift(x = 1) = x * 2
      optional_struct.shift
    end

    optional_defined_struct = Struct.new(:a).new(2).extend(Trustmark)
    optional_defined_struct.contract { raise "must not evaluate the contract" }
    optional_defined_struct_result = capture do
      optional_defined_struct.define_singleton_method(:shift) { |x = 1| x * 2 }
      optional_defined_struct.shift
    end

    RESULT = [
      required_result,
      defined_result,
      optional_result,
      optional_defined_result,
      required_struct_result,
      defined_struct_result,
      optional_struct_result,
      optional_defined_struct_result,
      [required.trustmark_enabled?, defined.trustmark_enabled?]
    ]
  RUBY

  def test_extending_non_module_objects_matches_pre_class_method_behavior
    %w[trustmark trustmark-runtime].each do |library|
      [false, true].each do |enabled|
        CASES.each do |name, body|
          status, stdout, stderr = run_case(library, enabled, body)
          detail = "#{stdout}#{stderr}"
          assert status, "#{library} enabled=#{enabled} #{name}: #{detail}"
          assert_equal expected(name, enabled), stdout.strip, "#{library} enabled=#{enabled} #{name}: #{detail}"
        end
      end
    end
  end

  def test_contract_on_individual_object_raises_declaration_error_when_checked
    %w[trustmark trustmark-runtime].each do |library|
      status, stdout, stderr = run_case(library, true, INDIVIDUAL_OBJECT_CONTRACT_ERROR_CASE)
      detail = "#{stdout}#{stderr}"
      assert status, "#{library} enabled: #{detail}"
      assert_equal expected_individual_object_errors, stdout.strip, "#{library} enabled: #{detail}"
    end
  end

  def test_contract_on_individual_object_is_inert_when_checks_disabled
    %w[trustmark trustmark-runtime].each do |library|
      status, stdout, stderr = run_case(library, false, INDIVIDUAL_OBJECT_CONTRACT_INERT_CASE)
      detail = "#{stdout}#{stderr}"
      assert status, "#{library} disabled: #{detail}"
      assert_equal expected_individual_object_inert, stdout.strip, "#{library} disabled: #{detail}"
    end
  end

  private

  def expected(name, enabled)
    case name
    when "object"
      ["Object", true, enabled].inspect
    when "struct"
      [1, true, enabled].inspect
    when "object_contract"
      [nil, enabled].inspect
    when "frozen"
      :frozen.inspect
    end
  end

  def expected_individual_object_errors
    object_error = [
      :error,
      "Trustmark::DeclarationError",
      "Trustmark does not support contracts on individual objects (Object); Trustmark contracts support classes and modules"
    ]
    anonymous_error = [
      :error,
      "Trustmark::DeclarationError",
      "Trustmark does not support contracts on individual objects (an instance of an anonymous class); Trustmark contracts support classes and modules"
    ]
    point_error = [
      :error,
      "Trustmark::DeclarationError",
      "Trustmark does not support contracts on individual objects (Point); Trustmark contracts support classes and modules"
    ]
    [
      object_error,
      object_error,
      object_error,
      object_error,
      anonymous_error,
      anonymous_error,
      anonymous_error,
      anonymous_error,
      point_error,
      [:ok, 6],
      [:ok, 8]
    ].inspect
  end

  def expected_individual_object_inert
    [[:ok, -2], [:ok, 4], [:ok, 2], [:ok, 2], [:ok, 6], [:ok, 6], [:ok, 2], [:ok, 2], [false, false]].inspect
  end

  def run_case(library, enabled, body)
    setup = if library == "trustmark-runtime"
      enabled ? "Trustmark.enable!" : ""
    else
      enabled ? "" : "Trustmark.disable!"
    end
    Dir.mktmpdir("trustmark-extend-non-module") do |dir|
      path = File.join(dir, "case.rb")
      File.write(path, <<~RUBY)
        require #{library.inspect}
        #{setup}
        #{body}
        print RESULT.inspect
      RUBY
      output, error, status = Open3.capture3(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), path)
      [status.success?, output, error]
    end
  end
end
