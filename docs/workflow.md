# Contribution workflow

Changes land on `main` through a pull request. Do not push directly to `main`.

## Required checks

These checks must pass before a pull request can merge:

- `CI / test (3.3)`
- `CI / test (3.4)`
- `CI / test (4.0)`
- `CI / test (4.1)`
- `oracle-guard`

The CI jobs run the Minitest suite, Trustmark's self-verification proofs, and the package smoke test on each supported Ruby. `oracle-guard` is separate: it compares the pull request with its merge base and fails when the change removes or weakens a correctness oracle.

## What oracle-guard protects

Contracts and proofs are the project's source of truth. A contract says what a method must do. An `--expect` entry says which proofs CI requires. A property test samples behavior that a single example can miss. Weakening any of those silently can make a change look correct while the guarantee that reviewers rely on has disappeared.

`oracle-guard` fails when a pull request:

- removes or edits a `requires`, `ensures`, or `pure` clause in `lib/`, `examples/`, or `test/`. Clause text is compared after whitespace is normalized. A move or rename is allowed when the same clause text reappears. Adding a clause is allowed.
- removes an `--expect` proof name, or changes a self-verification expectation from `PROVED` to a weaker result such as `UNSUPPORTED`, `UNKNOWN`, or `VACUOUS`.
- removes a property test file or method, or reduces its iteration or sample count. The repository currently identifies these by a `property` name, and by the exhaustive small-domain check `test_exhaustive_small_domain_agrees_with_executed_ruby`.
- deletes the formal-verification decision record, or removes lines from it. `main` does not currently contain that record under `docs/adr` or `docs/decisions`, so the check guards the limits stated in [docs/verification.md](verification.md) instead.

The check prints each flagged item. It runs again when a label is added or removed.

## Override

The check passes a flagged change only when the pull request has the label `oracle-guard-override`. Only maintainers can add labels. A maintainer applies that label after an explicit maintainer decision on that specific change. The override is not a general waiver for later pull requests.

CODEOWNERS stays advisory. It can ask for a review of contract or proof files. It does not replace `oracle-guard`, and it does not by itself block a merge.

## Limits

Keep the verification limits in the [README](../README.md) and in [docs/verification.md](verification.md) intact. Trustmark does not prove general Ruby, floating-point behavior, or whole programs.
