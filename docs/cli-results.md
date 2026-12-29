# CLI verification results

`trustmark verify` reports one line per contract obligation, normally:

```
<file>:<line>: <KIND> <Owner#method>: <detail>
```

For file-level problems the name is `<source>` instead of `Owner#method`.
Invalid Ruby syntax and files with no contracts are reported on line 1;
explicit refinements or redefinitions of the modeled semantics are reported
on the offending line.

The command exits 0 only when every result in the run is `PROVED` and, when
`--expect` is given, the proof names match the requested inventory exactly.
Each of the other result kinds below exits 1, and invalid command-line usage
exits 2. See [the verification model](verification.md) for what a proof
covers and does not cover.

## PROVED

The solver found no input that matches the declared Integer `inputs`,
satisfies the `requires` clauses, and violates an `ensures` clause in the
supported Integer model. This is a conditional result about the modeled
expressions, not a proof of general Ruby behavior.

Exit status: 0, provided every result in the run is PROVED and any `--expect`
inventory matches.

```
$ bundle exec exe/trustmark verify examples/counts.rb
examples/counts.rb:15: PROVED TrainingCounts#train: no counterexample in the supported Integer model
examples/counts.rb:26: PROVED TrainingCounts#untrain: no counterexample in the supported Integer model
```

## COUNTEREXAMPLE

An input matches the declared Integer `inputs`, satisfies the `requires`
clauses (or there are no preconditions), and violates an `ensures` clause.
The line lists the parameter names and a concrete input from the solver
model.

Exit status: 1.

```
$ bundle exec exe/trustmark verify examples/counterexample.rb
examples/counterexample.rb:15: COUNTEREXAMPLE SeatCredits#consume: remaining=a0, used=a1; ((a0 14) (a1 1))
```

Here `a0` and `a1` are the solver variables for `remaining` and `used`;
`((a0 14) (a1 1))` assigns `remaining = 14` and `used = 1`. The concrete
model values may differ across solver versions; every listed input satisfies
the preconditions and fails a postcondition. The same file also contains a
vacuous contract, shown under VACUOUS.

## UNSUPPORTED

The verifier could not interpret the declaration or method body in its
supported subset, for example a contract missing any of the required
`inputs`, `returns`, `ensures`, and `pure` declarations, or a body using
floating point, calls, or other unmodeled syntax. It is not a verdict about
correctness.

Exit status: 1.

```
$ bundle exec exe/trustmark verify examples/best_label.rb
examples/best_label.rb:13: UNSUPPORTED BestLabel#best_label: exactly one inputs declaration required for proof
```

## VACUOUS

The declared `requires` clauses cannot all be satisfied, so no input exists
for the proof obligation. A vacuous contract says nothing about any real
input and is treated as a failure rather than a proof.

Exit status: 1.

```
$ bundle exec exe/trustmark verify examples/counterexample.rb
examples/counterexample.rb:32: VACUOUS ImpossibleSeatCredits#consume: preconditions are unsatisfiable
```

## UNKNOWN

The solver reached no verdict: Z3 is unavailable or failed, the solver
returned `unknown`, the solve timed out, or the solver output was unexpected.
UNKNOWN is not a proof and fails the command.

Exit status: 1.

With Z3 unavailable on `PATH`:

```
$ bundle exec exe/trustmark verify examples/counts.rb
examples/counts.rb:15: UNKNOWN TrainingCounts#train: Z3 unavailable or failed: Errno::ENOENT
examples/counts.rb:26: UNKNOWN TrainingCounts#untrain: Z3 unavailable or failed: Errno::ENOENT
```
