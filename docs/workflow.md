# Contribution workflow

Changes land on `main` through a pull request. Do not push directly to `main`.

## Required checks

These checks must pass before a pull request can merge:

- `test (3.3)`
- `test (3.4)`
- `test (4.0)`
- `test (4.1)`
- `oracle-guard`

The CI jobs run the Minitest suite, Trustmark's self-verification proofs, and the package smoke test on each supported Ruby. `oracle-guard` is separate: it compares the pull request with its merge base and fails when the change removes or weakens a correctness oracle. The workflow runs the guard script from the base branch, so a pull request cannot disable the check by replacing that script. It prints the head SHA it evaluated.

## What oracle-guard protects

Contracts and proofs are the project's source of truth. A contract says what a method must do. An `--expect` entry says which proofs CI requires. A property test samples behavior that a single example can miss. Weakening any of those silently can make a change look correct while the guarantee that reviewers rely on has disappeared.

`oracle-guard` fails when a pull request:

- removes or edits a live `requires`, `ensures`, `pure`, `inputs`, or `returns` clause in `lib/`, `examples/`, or `test/`. Contracts are read from the parsed syntax tree and keyed by owner, method, and instance or singleton definition. A file move passes when that key stays the same. A clause that survives only in a string, heredoc, comment, or conditional does not count. Adding a clause is allowed.
- removes a live `--expect` proof name, drops `verify_self` from the Rakefile default task, or changes a self-verification expectation from `PROVED` to a weaker result such as `UNSUPPORTED`, `UNKNOWN`, or `VACUOUS`.
- removes, renames, skips, or changes a property test, or reduces an integer sample count in one. The repository currently identifies these by a `property` name, and by the exhaustive small-domain check `test_exhaustive_small_domain_agrees_with_executed_ruby`.
- changes `script/oracle_guard.rb`, `.github/workflows/oracle-guard.yml`, or `.github/workflows/ci.yml`.
- deletes the formal-verification decision record, or removes lines from it. `main` does not currently contain that record under `docs/adr` or `docs/decisions`, so the check guards the limits stated in [docs/verification.md](verification.md) instead.

The check prints each flagged item. It runs again when a label is added or removed.

## Override

The check passes a flagged change only when the pull request has the label `oracle-guard-override`. Only maintainers can add labels. A maintainer applies that label after reviewing that specific change. The label stays on the pull request. The override is not a general waiver for later pull requests.

CODEOWNERS stays advisory. It can ask for a review of contract or proof files. It does not replace `oracle-guard`, and it does not by itself block a merge.

## Limits

Keep the verification limits in the [README](../README.md) and in [docs/verification.md](verification.md) intact. Trustmark does not prove general Ruby, floating-point behavior, or whole programs.
