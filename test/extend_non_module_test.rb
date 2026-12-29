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
