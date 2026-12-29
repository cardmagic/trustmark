# Trustmark

[![CI](https://github.com/cardmagic/trustmark/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/cardmagic/trustmark/actions/workflows/ci.yml)
[![Gem Version](https://img.shields.io/gem/v/trustmark)](https://rubygems.org/gems/trustmark)
[![Downloads](https://img.shields.io/gem/dt/trustmark)](https://rubygems.org/gems/trustmark)
[![License](https://img.shields.io/badge/dynamic/json?url=https%3A%2F%2Frubygems.org%2Fapi%2Fv1%2Fgems%2Ftrustmark.json&query=%24.licenses%5B0%5D&label=license)](LICENSE)
[![OpenSSF Scorecard](https://api.scorecard.dev/projects/github.com/cardmagic/trustmark/badge)](https://scorecard.dev/viewer/?uri=github.com/cardmagic/trustmark)

Executable contracts and optional formal verification for Ruby. Describe what a
method promises immediately above the method, alongside RBS-inline or Sorbet
annotations. The same declaration can be enforced at runtime and, for a
deliberately restricted subset, checked without executing the Ruby program.

**Experimental v0.1.0.** The verifier is not a general-purpose Ruby
verifier. It proves supported integer expressions under explicit assumptions;
Ruby methods outside the subset are runtime-checked only, never reported proved.

## Installation

Install the [published RubyGem](https://rubygems.org/gems/trustmark):

```sh
gem install trustmark
```

To try the current source instead:

```sh
git clone https://github.com/cardmagic/trustmark.git
cd trustmark
bundle install
gem build trustmark.gemspec
gem install --local trustmark-0.1.0.gem
```

Ruby 3.3+ and Prism 1.8+ are required. Install the external solver only for verification (`brew install z3` on macOS; `sudo apt-get install z3` on Debian/Ubuntu). Runtime contracts do not run the solver.

## Runtime example

```ruby
require "trustmark"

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
end

TrainingCounts.new.train(8, 2)  # => 10
TrainingCounts.new.train(-1, 2) # raises Trustmark::PreconditionError
```

A precondition receives all positional arguments. A postcondition receives those
same arguments followed by the result; every normal return is checked. Optional
`inputs` and `returns` validate Ruby types. A method raising an exception is not
a normal return; its original exception propagates. `pure` is a declaration for
verification, not a runtime security sandbox. Contract predicates should be pure.

For an ordinary Ruby method, omit `inputs`, `returns`, and `pure` as appropriate:

```ruby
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
```

This has runtime enforcement, not a static proof of floating-point behavior.

## Verification

Install Z3 separately and put it on PATH. The normal runtime does not invoke Z3.
Run the solver against a source file without loading or evaluating that file:

```sh
bundle exec trustmark verify --expect 'TrainingCounts#train' --expect 'TrainingCounts#untrain' examples/counts.rb
# or, from a source checkout:
ruby -Ilib exe/trustmark verify examples/counts.rb
```

A successful result means no counterexample exists to the postcondition in the
supported integer model, assuming standard built-in Ruby Integer behavior. The
checker first tests that the preconditions are satisfiable; a vacuous contract,
counterexample, unsupported syntax, unavailable solver, or unknown result all
exit nonzero. Repeat `--expect OWNER#METHOD` to check the exact list of proof obligations in CI, so removing a declaration cannot silently produce a green build. This does not certify general Ruby execution or a whole classifier.

See [the verification model](docs/verification.md) for supported constructs,
assumptions and limitations, and [prior art](docs/prior-art.md) for reuse decisions.

## Trustmark verifies itself

Trustmark uses its own runtime contract DSL on the verifier's sort checks,
proof-result inventory, parameter extraction, and conjunction construction.
It also verifies three actual implementation helpers used by the verifier:
integer literal magnitude, the adjacent-method index, and the solver deadline
budget (milliseconds). CI checks the exact named obligations and exercises
mutated bodies that must produce counterexamples.

Run the self-check from a checkout:

```sh
bundle exec rake verify_self
```

This is dogfooding, **not an independent proof of the verifier's soundness**.
The AST translator, solver protocol, Ruby dispatch and Z3 remain in the trust
boundary. The solver deadline proof establishes the integer budget, not OS
scheduling guarantees.

## Development

Ruby 3.3+ and Prism 1.8+; CI tests Ruby 3.3, 3.4, 4.0 and 4.1. Z3 is required for verifier integration and self-verification tests.

```sh
bundle install
bundle exec rake
gem build trustmark.gemspec
```

MIT licensed. See [release notes](CHANGELOG.md) and [security policy](SECURITY.md).
