# frozen_string_literal: true
require_relative "tracepoint_helper"

require "minitest/autorun"
require "open3"
require "rbconfig"

class WithoutSorbetTest < Minitest::Test
  def test_contracts_run_without_loading_sorbet
    script = <<~'RUBY'
      require "trustmark"
      raise "sorbet loaded" if defined?(T::Sig)
      raise "sorbet loaded" if $LOADED_FEATURES.any? { |path| path.include?("sorbet-runtime") }

      klass = Class.new do
        extend Trustmark
        contract do
          requires { |x| x >= 0 }
          ensures { |x, result| result == x + 1 }
        end
        def increment(x)
          x + 1
        end
      end

      raise unless klass.new.increment(2) == 3
      begin
        klass.new.increment(-1)
        raise "missing precondition"
      rescue Trustmark::PreconditionError
      end
    RUBY
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), "-e", script)
    assert status.success?, output
  end
end
