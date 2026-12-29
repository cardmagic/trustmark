require "trustmark"

class BestLabel
  extend Trustmark

  # @rbs (Hash[String, Float]) -> String
  contract do
    requires { |scores| !scores.empty? && scores.values.all?(&:finite?) }
    ensures do |scores, result|
      scores.key?(result) && scores.values.all? { |score| score <= scores.fetch(result) }
    end
  end
  def best_label(scores)
    scores.max_by { |_, score| score }.first
  end
end
