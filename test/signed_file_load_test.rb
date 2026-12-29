# frozen_string_literal: true
require_relative "tracepoint_helper"

require "minitest/autorun"
require "open3"
require "rbconfig"

class SignedFileLoadTest < Minitest::Test
  def test_signed_contract_loads_from_a_file_without_preloading_prism
    script = <<~RUBY
      abort "Prism was loaded before Trustmark" if defined?(Prism) || $LOADED_FEATURES.any? { |feature| feature.end_with?("/prism.rb") }
      require "trustmark"
      require "sorbet-runtime"
      require "tmpdir"
      require "fileutils"
      path = File.join(Dir.mktmpdir("trustmark"), "trustmark_signed_file_load.rb")
      File.write(path, <<~SOURCE)
        class SignedFileLoad
          extend Trustmark
          extend T::Sig
          contract do
            ensures { |x, result| result == x }
          end
          sig { params(x: Integer).returns(Integer) }
          def ident(x) = x
        end
      SOURCE
      load path
      abort "signed contract returned the wrong value" unless SignedFileLoad.new.ident(1) == 1
      FileUtils.remove_entry(File.dirname(path))
    RUBY
    stdout, stderr, status = Open3.capture3(RbConfig.ruby, "-Ilib", "-e", script)
    assert status.success?, stderr
    assert_equal "", stdout
  end
end
