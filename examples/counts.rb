require "trustmark"

# A small classifier-shaped example: adding training observations cannot
# decrease a word count, and removing at most the count cannot make it negative.
class TrainingCounts
  extend Trustmark

  contract do
    inputs count: Integer, amount: Integer
    returns Integer
    requires { |count, amount| count >= 0 && amount >= 0 }
    ensures { |count, amount, result| result == count + amount && result >= count }
    pure
  end
  def train(count, amount)
    count + amount
  end

  contract do
    inputs count: Integer, amount: Integer
    returns Integer
    requires { |count, amount| count >= 0 && amount >= 0 && amount <= count }
    ensures { |count, amount, result| result == count - amount && result >= 0 }
    pure
  end
  def untrain(count, amount)
    count - amount
  end
end
