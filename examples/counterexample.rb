require "trustmark"

# A deliberately wrong seat-credit calculation: `consume` subtracts one credit
# more than `used`, so its postcondition fails for valid inputs.
class SeatCredits
  extend Trustmark

  contract do
    inputs remaining: Integer, used: Integer
    returns Integer
    requires { |remaining, used| remaining >= 0 && used >= 0 && used <= remaining }
    ensures { |remaining, used, result| result == remaining - used && result >= 0 }
    pure
  end
  def consume(remaining, used)
    remaining - used - 1
  end
end

# A vacuous contract: the precondition requires both `used <= remaining` and
# `used > remaining`, so no input can satisfy it.
class ImpossibleSeatCredits
  extend Trustmark

  contract do
    inputs remaining: Integer, used: Integer
    returns Integer
    requires { |remaining, used| remaining >= 0 && used >= 0 && used <= remaining && used > remaining }
    ensures { |remaining, used, result| result == remaining - used }
    pure
  end
  def consume(remaining, used)
    remaining - used
  end
end
