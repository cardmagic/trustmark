---
name: verify
description: >
  Use when setting up Trustmark, running its checks, or verifying a contract:
  install Ruby and Z3, run the test suite, self-verification, example proofs
  and the package smoke test, and interpret PROVED, COUNTEREXAMPLE,
  UNSUPPORTED, VACUOUS and UNKNOWN results.
---

# Trustmark verification

Trustmark adds executable Ruby contracts with optional formal verification. The `trustmark-runtime` gem is dependency-free and evaluates contracts at runtime; the full `trustmark` gem adds Prism parsing and an external Z3 solver for a small, pure Integer/Boolean model. Verification proves only supported Integer/Boolean expressions. It does not prove general Ruby, floating-point behavior, or a whole program.

Run commands from the repository root.

## Prerequisites and setup

Ruby 3.3+ is required; CI tests 3.3, 3.4, 4.0 and 4.1. Install Z3 separately before verification:

```sh
brew install z3
# or on Debian/Ubuntu:
sudo apt-get install z3
z3 --version
bundle install
```

Runtime contracts do not invoke Z3. `Gemfile.lock` is ignored and must not be committed.

## Verified commands

### Full suite and self-verification

```sh
bundle exec rake
```

The default task runs Minitest and `verify_self`. On current main it prints:

```text
207 runs, 1881 assertions, 0 failures, 0 errors, 0 skips
lib/trustmark/verifier/internal_arithmetic.rb:18: PROVED Trustmark::Verifier::InternalArithmetic#integer_magnitude: no counterexample in the supported Integer model
lib/trustmark/verifier/internal_arithmetic.rb:33: PROVED Trustmark::Verifier::InternalArithmetic#adjacent_method_index: no counterexample in the supported Integer model
lib/trustmark/verifier/internal_arithmetic.rb:45: PROVED Trustmark::Verifier::InternalArithmetic#solver_deadline_ms: no counterexample in the supported Integer model
```

Exit status 0. Warnings from Bundler about unrelated locally installed gems or from RDoc may appear; check the summary, the three `PROVED` lines and the exit status.

Run only the self-checks with:

```sh
bundle exec rake verify_self
```

Expected: the same three `PROVED` lines and exit 0. A single Minitest file can be run with `bundle exec rake test TEST=test/verifier_test.rb` (`24 runs, 125 assertions, 0 failures, 0 errors, 0 skips` on current main).

### Example proofs

```sh
bundle exec trustmark verify examples/counts.rb
```

Expected:

```text
examples/counts.rb:15: PROVED TrainingCounts#train: no counterexample in the supported Integer model
examples/counts.rb:26: PROVED TrainingCounts#untrain: no counterexample in the supported Integer model
```

Exit 0. To require the exact proof inventory, as recommended in the README:

```sh
bundle exec trustmark verify --expect 'TrainingCounts#train' --expect 'TrainingCounts#untrain' examples/counts.rb
```

The command fails when a proof name is missing or unexpected.

```sh
bundle exec trustmark verify examples/best_label.rb
```

Expected: `examples/best_label.rb:13: UNSUPPORTED BestLabel#best_label: exactly one inputs declaration required for proof`, exit 1. This example demonstrates runtime contracts on an ordinary Ruby method. It intentionally is not a proof target.

### Package smoke test

```sh
TRUSTMARK_DEPENDENCY_GEM_PATH="$(bundle exec ruby -rprism -e 'print Gem.loaded_specs.fetch("prism").base_dir')" bash script/package-smoke.sh
```

The script builds both gems, verifies the artifacts, installs them into an isolated gem home and checks the installed runtime and full gem. `TRUSTMARK_DEPENDENCY_GEM_PATH` lets the isolated install resolve Prism; set it as CI does. Expected: `Verified trustmark-0.4.0.gem, trustmark-runtime-0.4.0.gem`, passing isolated smoke checks, the two `counts.rb` proofs, intentional failures for `best_label.rb` and for verification without Z3, two `SHA256` lines, and exit 0.

## When Z3 is missing

Runtime contracts still work; the runtime gem never loads or invokes Z3. Verification fails closed. Removing `z3` from PATH makes the CLI report

```text
examples/counts.rb:15: UNKNOWN TrainingCounts#train: Z3 unavailable or failed: Errno::ENOENT
```

for each obligation and exit 1. `bundle exec rake` and `bundle exec rake verify_self` also need Z3. Install it and put it on PATH before verifying.

## Result meanings

- `PROVED`: no counterexample exists in the supported Integer model, conditional on the declared inputs and `requires`.
- `COUNTEREXAMPLE`: an input satisfies the preconditions and violates an `ensures` clause. Fix the implementation or the contract.
- `UNSUPPORTED`: the declaration is outside the proof subset. This is expected for `examples/best_label.rb`.
- `VACUOUS`: the preconditions are unsatisfiable. The CLI treats this as a failure.
- `UNKNOWN`: timeout, unavailable solver or unexpected output. The CLI treats this as a failure.

The CLI exits 0 only when every obligation is `PROVED` and the `--expect` inventory matches exactly. A successful proof is conditional on its preconditions; it does not establish that callers satisfy them.

## Verification limits

Trustmark proves only small, pure Integer/Boolean functions under explicit assumptions. It does not prove general Ruby, floating-point behavior, or a whole program. Arrays, hashes, loops, IO, native extensions, exceptions and arbitrary method calls are not modeled. Runtime contracts enforce their declarations at execution time but do not prove universal correctness. For security, billing or data-integrity requirements, keep ordinary Ruby guards and database constraints as the only always-on defense.

## Common pitfalls

- **Verification reports `UNKNOWN ... Errno::ENOENT`.** Z3 is not installed or not on PATH. Runtime contracts do not need it; verification does.
- **`best_label.rb` exits 1 with `UNSUPPORTED`.** That is the intended behavior. Do not weaken contracts or tests to make it pass.
- **`bundle exec rake` succeeds without proof output.** The default task includes `verify_self`; confirm Z3 is on PATH and the three `PROVED` lines are present.
- **Package smoke cannot find Prism.** Use the `TRUSTMARK_DEPENDENCY_GEM_PATH` command above. Do not commit `Gemfile.lock`.
- **Do not weaken a contract, an `--expect` entry, a property test or an oracle check** to get a green run. Report the failure instead.