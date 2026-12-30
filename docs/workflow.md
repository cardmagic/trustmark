# Contribution workflow

Changes land on `main` through a pull request. Do not push directly to `main`.

## Required checks

These checks must pass before a pull request can merge:

- `test (3.3)`
- `test (3.4)`
- `test (4.0)`
- `test (4.1)`
- `oracle-guard`

The CI jobs run the Minitest suite, Trustmark's self-verification proofs, and the package smoke test on each supported Ruby. `oracle-guard` is separate: it compares the pull request with its merge base and fails when the change removes or weakens a correctness oracle. It prints the pull request head SHA and the merge commit it evaluated.

The check targets accidental or low-effort weakening. It is not a guarantee that every deliberate bypass is impossible.

## What oracle-guard protects

Contracts and proofs are the project's source of truth. A contract says what a method must do. An `--expect` entry says which proofs CI requires. A property test samples behavior that a single example can miss. Weakening any of those silently can make a change look correct while the guarantee that reviewers rely on has disappeared.

`oracle-guard` fails when a pull request:

- removes or edits a live `requires`, `ensures`, `pure`, `inputs`, or `returns` clause in `lib/`, `examples/`, or `test/`. Contracts are read from the parsed syntax tree, including contracts inside `Class.new`, `Module.new`, `class_eval`, `module_eval`, and `instance_eval` blocks, with or without an explicit receiver. Named contracts are keyed by owner, method, and instance or singleton definition. Anonymous contracts are matched by content within a file. A rename passes only when the destination stays in the same top-level area and is still discovered by `test/**/*_test.rb` or loaded the same way. A clause that survives only in a string, heredoc, comment, or conditional does not count. Adding a clause is allowed.
- changes the `Rakefile` in any way, including deletion or rename. Any Rakefile change needs the override.
- adds a `Trustmark.disable!` call in `lib/`, `test/`, or `examples/`.
- adds or moves a file-level early exit in `lib/`, `test/`, `examples/`, or the `Rakefile`. A file-level early exit is a `return`, or a call to `exit`, `exit!`, or `abort` with any receiver, that is not inside a method, block, or lambda. An existing early exit moved before contracts, classes, or methods it previously followed counts as new. Any newly added `__END__` is flagged.
- removes a live `--expect` proof name outside the Rakefile, or changes a self-verification expectation from `PROVED` to a weaker result such as `UNSUPPORTED`, `UNKNOWN`, or `VACUOUS`.
- removes, renames, skips, or changes a property test, or reduces an integer sample count in one. The repository currently identifies these by a `property` name, and by the exhaustive small-domain check `test_exhaustive_small_domain_agrees_with_executed_ruby`. A property test under a conditional does not count as live.
- changes `script/oracle_guard.rb`, `.github/workflows/oracle-guard.yml`, or `.github/workflows/ci.yml`.
- deletes the formal-verification decision record, or removes lines from it. `main` does not currently contain that record under `docs/adr` or `docs/decisions`, so the check guards the limits stated in [docs/verification.md](verification.md) instead.

The check prints each flagged item. It runs again when a label is added or removed.

## Override

The check passes a flagged change only when the pull request has the label `oracle-guard-override`. Only maintainers can add labels. A maintainer applies that label after reviewing that specific change. The label stays on the pull request. The override is not a general waiver for later pull requests.

CODEOWNERS stays advisory. It can ask for a review of contract or proof files. It does not replace `oracle-guard`, and it does not by itself block a merge.

## Limits

The guard looks for removed or weakened oracles in the pull request diff. It does not prove that a change is correct.

Under `pull_request`, GitHub runs the workflow definition from the pull request. A deliberate edit to that workflow is a known limit. Workflow changes are flagged only when the modified workflow still runs the guard. Maintainers review workflow changes. After the guard exists on the base branch, the job runs the base branch copy of `script/oracle_guard.rb` with a pinned Prism gem, not the pull request's bundle. Edits to live contract clauses fail because each clause is compared by its complete syntax tree, including string contents.

Metaprogramming that redefines the contract DSL is out of scope for this check. The test suite is what catches those changes. Eval strings and dynamic dispatch such as `send(:exit)` are also out of scope.

Any Rakefile change needs the override, including changes that leave the same task names and `--expect` strings in the file.

Keep the verification limits in the [README](../README.md) and in [docs/verification.md](verification.md) intact. Trustmark does not prove general Ruby, floating-point behavior, or whole programs.
