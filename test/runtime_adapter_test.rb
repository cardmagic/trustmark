require "fileutils"
require "minitest/autorun"
require_relative "tracepoint_helper"
require "open3"
require "rbconfig"

class RuntimeAdapterTest < Minitest::Test
  def ruby(code)
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), "-e", code)
    assert status.success?, output
  end

  def test_runtime_defaults_to_inert_without_hooks_or_wrappers
    ruby <<~'CODE'
      require "trustmark-runtime"
      raise "default checked" if Trustmark.enabled?
      klass = Class.new do
        extend Trustmark
        contract { raise "must not evaluate the declaration" }
        def echo(x, y: 2, &block) = block.call(x + y)
        private
        contract { raise "must not evaluate" }
        def hidden(x) = x
      end
      raise unless klass.instance_method(:echo).parameters == [[:req, :x], [:key, :y], [:block, :block]]
      raise unless klass.instance_method(:echo).source_location.first == "-e"
      raise unless klass.private_method_defined?(:hidden)
      raise unless klass.new.echo(2, y: 4) { |n| n * 2 } == 12
      raise unless klass.new.send(:hidden, 7) == 7
      raise unless klass.trustmark_contracts.empty? && !klass.trustmark_enabled?
      raise if klass.singleton_class.ancestors.any? { |mod| mod.name.to_s.start_with?("Trustmark") && (mod.instance_methods(false).include?(:method_added) || mod.private_instance_methods(false).include?(:method_added)) }
      raise if defined?(Prism) || defined?(Trustmark::Verifier)
    CODE
  end

  def test_explicit_mode_applies_only_to_new_class_extensions
    ruby <<~'CODE'
      require "trustmark/runtime"
      def contracted
        Class.new do
          extend Trustmark
          contract do
            inputs x: Integer
            requires { |x| x > 0 }
            ensures { |x, result| result == x + 1 }
          end
          def next_value(x) = x + 1
        end
      end
      before = contracted
      Trustmark.enable!
      checked = contracted
      before.extend(Trustmark)
      raise unless before.new.next_value(-2) == -1 && !before.trustmark_enabled?
      raise unless checked.trustmark_enabled? && checked.new.next_value(2) == 3
      begin
        checked.new.next_value(-1)
        raise "missing precondition"
      rescue Trustmark::PreconditionError
      end
      Trustmark.disable!
      raise unless checked.trustmark_enabled?
      checked.extend(Trustmark)
      begin
        checked.new.next_value(-1)
        raise "disabled existing checks"
      rescue Trustmark::PreconditionError
      end
      after = contracted
      raise unless after.new.next_value(-2) == -1 && !after.trustmark_enabled?
    CODE
  end

  def test_full_entrypoint_preserves_previous_default_and_explicit_disable
    ruby <<~'CODE'
      require "trustmark-runtime"
      require "trustmark"
      raise unless Trustmark.enabled?
      class Counts
        extend Trustmark
        contract { requires { |x| x > 0 } }
        def twice(x) = x * 2
      end
      raise unless Counts.new.twice(2) == 4
      begin
        Counts.new.twice(0)
        raise "missing check"
      rescue Trustmark::PreconditionError
      end
    CODE
    ruby <<~'CODE'
      require "trustmark-runtime"
      Trustmark.disable!
      require "trustmark"
      raise if Trustmark.enabled?
      class Counts
        extend Trustmark
        contract { raise "must not run" }
        def twice(x) = x * 2
      end
      raise unless Counts.new.twice(0) == 0
    CODE
  end

  def test_disabled_dsl_does_not_interfere_with_method_added
    ruby <<~'CODE'
      require "trustmark-runtime"
      klass = Class.new do
        extend Trustmark
        def self.method_added(name)
          (@recorded ||= []) << name
          super
        end
        def self.recorded = @recorded
        contract { raise "must not evaluate" }
        def value(x) = x
        def value(x) = x + 1
      end
      raise unless klass.recorded == [:value, :value]
      raise unless klass.new.value(1) == 2
    CODE
  end

  def test_runtime_only_signed_redefinition_keeps_the_contract
    path = File.join(Dir.mktmpdir("trustmark"), "trustmark_runtime_only_redef.rb")
    File.write(path, <<~RUBY)
      require "trustmark-runtime"
      require "sorbet-runtime"
      raise "prism loaded" if defined?(Prism)
      Trustmark.enable!
      [true, false].product([false, true], [false, true]).each do |trustmark_first, call_first, resign|
        klass = Class.new do
          extend(trustmark_first ? Trustmark : T::Sig)
          extend(trustmark_first ? T::Sig : Trustmark)
          contract { ensures { |x, result| result >= x } }
          sig { params(x: Integer).returns(Integer) }
          def increase(x) = x + 1
        end
        klass.new.increase(1) if call_first
        klass.class_eval do
          sig { params(x: Integer).returns(Integer) } if resign
          def increase(x) = 0
        end
        begin
          klass.new.increase(1)
          raise "contract dropped"
        rescue Trustmark::PostconditionError
        end
      end
    RUBY
    output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), path)
    assert status.success?, output
  ensure
    FileUtils.remove_entry(File.dirname(path)) if path && File.directory?(File.dirname(path))
  end

  def test_signed_eval_string_is_rejected_on_both_require_paths
    script = <<~'RUBY'
      require ARGV.fetch(0)
      require "sorbet-runtime"
      Trustmark.enable! if ARGV.fetch(0) == "trustmark-runtime"
      klass = Class.new { extend Trustmark; extend T::Sig }
      begin
        klass.class_eval("contract { ensures { |x, result| result == x } }\nsig { params(x: Integer).returns(Integer) }\ndef ident(x) = x\n")
        raise "signed eval string accepted"
      rescue Trustmark::DeclarationError
      end
    RUBY
    %w[trustmark trustmark-runtime].each do |feature|
      output, status = Open3.capture2e(RbConfig.ruby, "-I", File.expand_path("../lib", __dir__), "-e", script, feature)
      assert status.success?, output
    end
  end
end
