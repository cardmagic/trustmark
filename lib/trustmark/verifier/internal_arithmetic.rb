# frozen_string_literal: true

# Loaded by trustmark/verifier after the Trustmark and Verifier modules exist.
# These are real implementation helpers, not examples or copies. Keeping the
# supported integer subset in a separate file gives CI an exact proof inventory.
module Trustmark::Verifier::InternalArithmetic
  extend Trustmark

  private

  contract do
    inputs value: Integer
    returns Integer
    ensures { |value, result| result >= 0 }
    ensures { |value, result| (value >= 0 && result == value) || (value < 0 && result == -value) }
    pure
  end
  def integer_magnitude(value)
    if value < 0
      -value
    else
      value
    end
  end

  contract do
    inputs index: Integer
    returns Integer
    requires { |index| index >= 0 }
    ensures { |index, result| result == index + 1 && result > index }
    pure
  end
  def adjacent_method_index(index)
    index + 1
  end

  contract do
    inputs timeout_ms: Integer
    returns Integer
    requires { |timeout_ms| timeout_ms >= 1 && timeout_ms <= 60_000 }
    ensures { |timeout_ms, result| result == timeout_ms + 1_000 }
    ensures { |timeout_ms, result| result > timeout_ms && result >= 1_001 && result <= 61_000 }
    pure
  end
  def solver_deadline_ms(timeout_ms)
    timeout_ms + 1_000
  end
end
