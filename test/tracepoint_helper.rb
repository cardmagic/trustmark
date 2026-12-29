# frozen_string_literal: true

require "minitest/autorun"

module TracePointBaseline
  def before_setup
    @trustmark_tracepoint_baseline = TracePointBaseline.enabled_count
    super
  end

  def after_teardown
    super
    actual = TracePointBaseline.enabled_count
    assert_equal @trustmark_tracepoint_baseline, actual, "enabled TracePoint count changed"
  end

  def self.enabled_count
    count = 0
    ObjectSpace.each_object(TracePoint) { |trace| count += 1 if trace.enabled? }
    count
  end
end

Minitest::Test.prepend(TracePointBaseline)
