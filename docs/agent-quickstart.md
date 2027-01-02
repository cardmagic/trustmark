# Agent quickstart for Trustmark

Trustmark adds design-by-contract runtime contracts to Ruby methods: `requires` and `ensures` predicates checked at the method boundary, plus an optional static proof for a small, pure subset. Use it to make an existing invariant explicit and testable, not to replace ordinary validation. Add the gem `trustmark` for runtime checks and the verifier, or the dependency-free gem `trustmark-runtime` when a library should ship with checks disabled by default.

## When to reach for Trustmark

Reach for it when a method boundary guards an invariant that is easy to break
silently:

- Billing, quotas, credits, ledgers, and counters (for example, "this seat
  counter never goes negative").
- State machines and valid transitions between states.
- Postconditions that scope results to a tenant, user, or organization.
- Service-object and API boundaries where inputs come from outside.

Skip it for plain CRUD, controllers, and views, where a database constraint, a
simple guard, or a request-layer check is the better fit.

## Add a contract

Add the gem to your bundle (`gem "trustmark"`) and declare a contract directly
above the method. This example checks that consuming seats never exceeds the
remaining balance and that the result stays non-negative:

```ruby
# lib/seat_credits.rb
require "trustmark"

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
    remaining - used
  end
end
```

With checks enabled, a valid call returns normally and an invalid call raises
before the method body runs:

```sh
bundle exec ruby -Ilib -e 'require "seat_credits"; p SeatCredits.new.consume(5, 2)'
bundle exec ruby -Ilib -e 'require "seat_credits"; SeatCredits.new.consume(5, 6)'
```

## Verify in CI

Run `trustmark verify` with one `--expect OWNER#method` per proof you require.
The command fails if any named proof disappears, or if the proofs found do not
match that list exactly. It needs Z3 installed separately and on `PATH`; runtime
checks never invoke Z3. Run it in CI after your tests:

```sh
bundle exec trustmark verify --expect 'SeatCredits#consume' lib/seat_credits.rb
```

`SeatCredits#consume` is `pure` and uses only required `Integer` arguments, so
Z3 can prove its postcondition in the supported integer model. Add `pure` only
for small pure functions; stateful methods and methods outside the supported
Integer/Boolean model are runtime-checked only.

## Limits

- Runtime checks are not proofs. A proof is conditional on its declared
  `inputs` and `requires` clauses and says nothing about callers that do not
  satisfy them.
- Z3 proofs cover only small, pure Integer/Boolean functions in the supported
  model. They do not prove general Ruby, floating-point behavior, or whole
  programs.
- Keep ordinary validation, authorization checks, and database constraints in
  production; never rely on a contract as the only guard for a critical
  invariant.
