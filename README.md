# Trustmark

[![CI](https://github.com/cardmagic/trustmark/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/cardmagic/trustmark/actions/workflows/ci.yml)
[![Gem Version](https://img.shields.io/gem/v/trustmark)](https://rubygems.org/gems/trustmark)
[![Downloads](https://img.shields.io/gem/dt/trustmark)](https://rubygems.org/gems/trustmark)
[![License](https://img.shields.io/badge/dynamic/json?url=https%3A%2F%2Frubygems.org%2Fapi%2Fv1%2Fgems%2Ftrustmark.json&query=%24.licenses%5B0%5D&label=license)](https://github.com/cardmagic/trustmark/blob/main/LICENSE)
[![OpenSSF Scorecard](https://api.scorecard.dev/projects/github.com/cardmagic/trustmark/badge)](https://scorecard.dev/viewer/?uri=github.com/cardmagic/trustmark)

Design by contract for Ruby: executable runtime contracts and optional formal verification. Declare a method's preconditions and postconditions immediately above the method, alongside RBS-inline or Sorbet annotations. The same declaration can be enforced automatically at runtime and, for a deliberately restricted subset, checked without executing the Ruby program.

**Experimental.** The verifier is not a general-purpose Ruby
verifier. It proves supported integer expressions under explicit assumptions;
Ruby methods outside the subset are runtime-checked only, never reported proved.

## Why Trustmark

Coding agents tend to overfit to the example tests they can see and can break
invariants nobody wrote down. A contract is a mechanical check at the method
boundary: when checks are enabled, a failed precondition or postcondition
raises on that call, in tests or at runtime. Writing code is cheap and review is expensive, so reviewers can
focus on what must always be true instead of reading every line.

It pays off for billing, quotas, ledgers and counters; state machines;
multi-tenant or authorization scoping, written as postconditions; and
service-object and API boundaries. Plain CRUD, controllers, and views are
usually a poor fit.

```ruby
require "trustmark"

class SeatCredits
  extend Trustmark

  contract do
    inputs remaining: Integer, used: Integer
    returns Integer
    requires { |remaining, used| remaining >= 0 && used >= 0 && used <= remaining }
    ensures { |remaining, used, result| result == remaining - used && result >= 0 }
  end
  def consume(remaining, used)
    remaining - used
  end
end
```

In Rails apps the main value is runtime and test-time contract checks. Z3
proofs apply only to small, pure Integer/Boolean functions. They do not prove general
Ruby, floating point, or a whole program. Keep `NOT NULL`, `UNIQUE`, and
`CHECK` on the database where they fit, and use Trustmark for behavioral
guarantees across method calls.

Treat contracts as human-owned specs and review diffs to them carefully, for
example with CODEOWNERS or a required review on contract changes. In CI, pass
`trustmark verify --expect OWNER#METHOD` once per intended proof. The command
fails if a listed proof obligation disappears, and it also fails if the proof
names found do not match that list exactly.

## Installation

Install the [published RubyGem](https://rubygems.org/gems/trustmark):

```sh
gem install trustmark
```

See the [changelog](CHANGELOG.md) for the changes in each release.

To try the current source instead:

```sh
git clone https://github.com/cardmagic/trustmark.git
cd trustmark
bundle install
gem build trustmark-runtime.gemspec
gem build trustmark.gemspec
gem install --local trustmark-runtime-0.4.0.gem trustmark-0.4.0.gem
```

Ruby 3.3+ is required. The full gem depends on `trustmark-runtime` and Prism
1.8+; install Z3 separately only for verification (`brew install z3` on macOS;
`sudo apt-get install z3` on Debian/Ubuntu).

### Runtime-only library and Rails usage

The `trustmark-runtime` gem has **zero gem dependencies**. It provides the
same `extend Trustmark` declaration DSL, but checks are disabled by default.
No contract block is evaluated, no method is wrapped, and neither Prism nor
Z3 is loaded. This is appropriate for a library whose consumers should not
pay for contracts on every call.

```ruby
# Gemfile (application)
gem "trustmark-runtime"
gem "trustmark", group: [:development, :test], require: false
```

```ruby
# config/application.rb, before Bundler.require(*Rails.groups) and before
# loading any contracted classes (including library dependencies).
require "trustmark-runtime"
Trustmark.enable! if Rails.env.development? || Rails.env.test?
```

```ruby
# In the library or application's source
require "trustmark-runtime"

class SeatCredits
  extend Trustmark

  contract do
    requires { |remaining, used| remaining >= used && used >= 0 }
    ensures { |remaining, used, result| result == remaining - used }
  end
  def consume(remaining, used)
    remaining - used
  end
end
```

A gem can use `spec.add_dependency "trustmark-runtime"` and isolate its own
checks with a named scope (`extend Trustmark.scope(:my_gem)`). Named scopes
default to inert even if the host application calls `require "trustmark"` or
`Trustmark.enable!`; callers opt in explicitly with
`Trustmark.enable!(:my_gem)` before loading the gem's classes.

Applications opt into global checks before loading contracted classes
(`Trustmark.enable!`); `Trustmark.disable!` selects inert mode for subsequent
class extensions. These switches do not retrofit or remove wrappers on
already-loaded classes. `SeatCredits.trustmark_enabled?` reports the class's
selected mode. The full `require "trustmark"` entrypoint continues to enable
checks by default for existing users, unless the application has explicitly
chosen a mode.

**A proof is conditional on its preconditions.** A verified method satisfies
its `ensures` clauses only for inputs satisfying its declared types and
`requires` clauses, under the supported mathematical model. A proof does
not establish that every production caller obeys those assumptions. In
disabled mode neither the input types nor `requires` or `ensures` are enforced.

Disabled mode is not a security boundary. Keep authorization, billing limits,
validation of external inputs, and database constraints enforced in production
with ordinary Ruby guards and database constraints. Use optional contracts for
algorithmic invariants and regression detection; enable runtime checks in
production too when their assurance justifies the cost. Never depend on an
optional contract as the only guard for a production-critical invariant.

CI should run checked-mode tests and the exact proof inventory separately.
Z3 proves the same source declarations regardless of the runtime mode.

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

A precondition receives the bound method arguments, including optional and
keyword defaults. It may take those arguments positionally, by keyword when
the method itself uses keywords, or with positional parameters followed by
keyword parameters. A postcondition receives the same arguments followed by
the result; every normal return is checked. Optional `inputs` and
`returns` validate Ruby types. A method raising an exception is not a normal
return; its original exception propagates. `pure` is a declaration for
verification, not a runtime security sandbox. Contract predicates should be
pure. Runtime contracts also apply to class methods declared with `def self.x`
or inside `class << self`, and to `module_function` methods, including signed
`module_function` methods with literal defaults. Reopening a module that used
`module_function` keeps plain Ruby's visibility: a later plain `def` replaces
only the instance method (public) and retains the previous contract unless the
reopen declares a new contract, while the earlier module-level copy keeps its
original method and contract; an explicit `module_function` in the reopen
exports the new definition. A pending contract on a class
method declared in a `class_eval` or `module_eval` string that names a file
still loads and enforces its contract when Trustmark can resolve the source at
the call site: a named literal, escaped literal, interpolated string or heredoc
whose `def self.x` or `class << self` declaration is written literally,
concatenated literals, or a single unconditional earlier local-variable or
constant assignment that is not reassigned, mutated or used unsafely before
the eval call. A declaration assembled by interpolation is not guaranteed to
be detected. A pending contract followed by `define_singleton_method`, by any
other generated singleton method, by a singleton method that was not declared
with `def self.x` or inside `class << self`, or by a singleton declaration in a
`class_eval` or `module_eval` string that does not name a file or whose source
Trustmark cannot resolve, raises `Trustmark::DeclarationError`. String defaults
keep the source file's encoding. For `pure` methods, the verifier also proves
literal `Integer`/`Boolean` defaults, keyword parameters, and class methods
(`Owner.method`); rest, keyword-rest, post-required, block, and non-literal
defaults remain runtime-only.

Contracts apply only to classes and modules. Extending an individual object
with Trustmark remains supported; singleton methods defined on such an object
without a pending contract stay plain Ruby, while a pending contract followed
by a singleton method on an individual object raises
`Trustmark::DeclarationError`.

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

For stateful methods and mixed files that also contain Z3-proved `pure`
helpers, `contract` supports `runtime_only`, `guard`, and `snapshot`, and
classes can declare `invariant` blocks:

```ruby
class Ledger
  extend Trustmark.scope(:ledger)

  invariant do
    guard { @consistent }
    check { @total >= 0 }
  end

  contract do
    runtime_only
    guard { @consistent }
    snapshot { @total }
    ensures { |amount, _result, before| @total == before + amount }
  end
  def deposit(amount)
    @total += amount
  end
end
```

`runtime_only` contracts and `invariant` blocks are skipped by
`trustmark verify` (so proved `pure` methods in the same file remain verifiable
with `--expect`) and are not evaluated at all when the scope is disabled.
Declare `invariant` blocks before aliasing contracted methods so aliases
include the invariant check; module `invariant` blocks apply to instance
methods rather than `module_function` singleton copies. Plain (non-stateful)
subclass contracts are not automatically rewrapped if an unmarked superclass
later includes an unmarked module that already includes an invariant module;
perform such includes before defining subclass contracts or use a stateful
contract. Reentrant invariant deferral is tracked per fiber, so calling a
contracted method on `self` from inside another fiber (such as
`Enumerator#next`) is checked as an outermost call.

## Sorbet

When contract checks are enabled, a contract and a Sorbet `sig` can be placed
on the same method, with `extend Trustmark` and `extend T::Sig` in either
order. See [the verification model](docs/verification.md) for the supported
declaration layouts and restrictions.

## Verification

Install Z3 separately and put it on PATH. The normal runtime does not invoke Z3.
Run the solver against a source file without loading or evaluating that file:

```sh
bundle exec trustmark verify --expect 'TrainingCounts#train' --expect 'TrainingCounts#untrain' examples/counts.rb
# Mutate proved method bodies to verify ensures catches changes (rejects tautological postconditions):
bundle exec trustmark verify --mutate --expect 'TrainingCounts#train' --expect 'TrainingCounts#untrain' examples/counts.rb
# Guard a git branch against removed or weakened contracts, invariants, --expect entries, property tests, or verification docs:
bundle exec trustmark guard --base origin/main
# or, from a source checkout:
ruby -Ilib exe/trustmark verify examples/counts.rb
```

A successful result means no counterexample exists to the postcondition in the
supported integer model, assuming standard built-in Ruby Integer behavior. The
modeled subset includes arbitrary-precision Integer literals, `Trustmark::Boolean`,
`+`, `-`, `*`, `/` and `%` (with proved positive divisors), comparisons, boolean
logic, `if`/`elsif`/`else`, immutable single-assignment local bindings, same-file
lexical Integer constants, `.zero?`, `.positive?`, `.negative?`, `.abs`,
`.between?`, `.clamp` (with proved `min <= max`), class methods (`Owner.method`),
literal Integer/Boolean defaults and keyword parameters, and compositional calls
to same-file proved helpers. The
checker first tests that the preconditions are satisfiable; a vacuous contract,
counterexample, unsupported syntax, unavailable solver, or unknown result all
exit nonzero. Repeat `--expect OWNER#METHOD` to check the exact list of proof obligations in CI, so removing a declaration cannot silently produce a green build. This does not certify general Ruby execution or a whole classifier.

See [the verification model](docs/verification.md) for supported constructs,
assumptions and limitations, and [prior art](docs/prior-art.md) for reuse decisions.
See [CLI verification results](https://github.com/cardmagic/trustmark/blob/main/docs/cli-results.md)
for each result kind and its exit status, and the
[counterexample example](https://github.com/cardmagic/trustmark/blob/main/examples/counterexample.rb)
for a failing postcondition and a vacuous contract.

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

## Contributing

Open a pull request against `main`. The required checks, what `oracle-guard` protects, and the maintainer override are described in [the contribution workflow](docs/workflow.md). CODEOWNERS stays advisory.

## Development

Ruby 3.3+ and Prism 1.8+; CI tests Ruby 3.3, 3.4, 4.0 and 4.1. Z3 is required for verifier integration and self-verification tests.

```sh
bundle install
bundle exec rake
gem build trustmark-runtime.gemspec
gem build trustmark.gemspec
```

MIT licensed. See [release notes](CHANGELOG.md) and [security policy](SECURITY.md).

### Releasing the pair

The version tag builds and tests both gems. The release workflow checks their
exact filenames, versions and dependency relationship, publishes the runtime
first, and publishes the full gem only after runtime succeeds. Re-run failed
jobs rather than re-publishing a runtime that already succeeded.

Both `trustmark-runtime` and `trustmark` use [RubyGems trusted
publishing](https://guides.rubygems.org/trusted-publishing/adding-a-publisher/)
with owner `cardmagic`, repository `trustmark`, workflow `publish.yml` and
environment `rubygems-release`. Use a new version for the next release;
published versions cannot be overwritten.
