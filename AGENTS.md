# Contributing to Trustmark

## Project overview

Trustmark is an experimental, MIT-licensed library for executable Ruby contracts with optional formal verification. A `contract` block goes above a method and declares preconditions (`requires`), postconditions (`ensures`) and purity (`pure`), alongside RBS-inline or Sorbet annotations. See [README.md](README.md) and [docs/verification.md](docs/verification.md).

The repository builds two gems:

- **`trustmark-runtime`** (`require "trustmark-runtime"`) has zero gem dependencies. Its checks are disabled by default: no contract block runs and no method is wrapped. `Trustmark.enable!` and `Trustmark.disable!` apply to receivers that extend Trustmark afterward; they do not change already-loaded ones.
- **`trustmark`** (`require "trustmark"`) depends on the exact same version of `trustmark-runtime` and on Prism. It enables checks by default unless a mode was chosen explicitly, and adds the verifier and the `trustmark` command. The full gem uses Prism to analyze source for verification and to recover Sorbet-signed methods.

Both gems use the version in `lib/trustmark/version.rb`. Keep `trustmark-runtime` free of dependencies on Prism, Z3 and other gems. When changing shared runtime behavior, consider both entry points with checks enabled and disabled. `test/extend_non_module_test.rb` shows the subprocess pattern for testing separate load modes.

Trustmark requires Ruby 3.3 or later. The full gem requires Prism >= 1.8 and < 3. `sorbet-runtime` is an optional integration and a development dependency.

## Repository layout

- `lib/`: entry points `lib/trustmark.rb` and `lib/trustmark-runtime.rb`. The shared runtime is in `lib/trustmark/runtime.rb` (public DSL), `internal.rb` (method wrappers), `method_shape.rb` (parameter shapes and literal defaults) and `sorbet_adapter.rb`. The full gem adds `sorbet_source.rb`, `verifier.rb` and `verifier/internal_arithmetic.rb`.
- `exe/`: the `trustmark` command-line tool.
- `test/`: Minitest tests; only `test/**/*_test.rb` files run automatically.
- `docs/`: verification model, CLI results, prior art and the release process.
- `examples/`: contracts that can be proved, contracts that are runtime-only, and deliberate verification failures.
- `script/`: package smoke test and release artifact checks.

## Setup and commands

Run these from the repository root:

```sh
bundle install
bundle exec rake
bundle exec rake verify_self
bundle exec rake test TEST=test/verifier_test.rb
```

`bundle exec rake` runs the Minitest suite and then `verify_self`, which proves three specific helpers in `lib/trustmark/verifier/internal_arithmetic.rb`. This is not an independent proof of the whole verifier.

```sh
bundle exec trustmark verify --expect 'TrainingCounts#train' --expect 'TrainingCounts#untrain' examples/counts.rb
ruby -Ilib exe/trustmark verify examples/counts.rb
bundle exec trustmark verify examples/best_label.rb
```

`examples/counts.rb` proves two methods and exits 0. `examples/best_label.rb` intentionally reports `UNSUPPORTED` and exits 1. Each `--expect OWNER#METHOD` adds a required proof; the command fails if the set of proofs does not match exactly. See [docs/cli-results.md](docs/cli-results.md) for result meanings and exit statuses.

To build and test the packaged gems as CI does:

```sh
TRUSTMARK_DEPENDENCY_GEM_PATH="$(bundle exec ruby -rprism -e 'print Gem.loaded_specs.fetch("prism").base_dir')" bash script/package-smoke.sh
```

Z3 is optional for runtime contracts, which never invoke it. It is required for static verification and for the full test run. Install it separately with `brew install z3` on macOS or `sudo apt-get install z3` on Debian/Ubuntu, and put it on PATH.

A step-by-step procedure is in [.claude/skills/verify/SKILL.md](.claude/skills/verify/SKILL.md).

## Coding conventions

- Start new library files with `# frozen_string_literal: true`, indent with two spaces, and use double-quoted strings for ordinary text, as most of `lib/` does.
- Namespace code under `module Trustmark`. Keep implementation details out of the public DSL, which uses `extend Trustmark` on user classes and modules.
- Use `require_relative` within the library where neighboring files do, and standard `require` for libraries. Reject invalid contract declarations with `Trustmark::DeclarationError` rather than silently skipping a contract.
- Add Minitest regression tests for behavior changes. Preserve return values, raised exceptions, method visibility and passed blocks of contracted methods.
- Record user-facing changes under `Unreleased` in [CHANGELOG.md](CHANGELOG.md). Do not commit `Gemfile.lock` or built gems; both are ignored.

## Performance

The required-positional wrapper, `install_required_positional_wrapper` in `lib/trustmark/internal.rb`, is the hot path for contracted method calls. Optional and keyword parameters use a separate path. Keep the required-positional path small, avoid adding per-call allocations or work, and compare runtime overhead before and after any change that touches it. Preserve the inert behavior when checks are disabled.

## Documentation and verification limits

- Never claim that Trustmark proves general Ruby, floating-point behavior, or whole programs. Keep the limits stated in [README.md](README.md) intact in all documentation.
- The verifier reads source without executing it and proves only small, pure Integer/Boolean functions under explicit assumptions. Rest, keyword-rest, post-required, block, and non-literal default parameters are runtime-only. Runtime checks are not proofs.
- The verifier is fail-closed. Unsupported syntax, unsatisfiable preconditions, counterexamples, timeouts, a missing solver and unexpected solver output must never be reported as `PROVED` or produce a successful verification. Treat unknown cases as failures rather than making them permissive.
- Trustmark is not a security sandbox. Keep the advice to retain ordinary validation and database constraints; see [SECURITY.md](SECURITY.md).

## CI and pull requests

- The contribution workflow, required checks, and the `oracle-guard` override are described in [docs/workflow.md](docs/workflow.md).
- [.github/workflows/ci.yml](.github/workflows/ci.yml) runs `bundle exec rake` and the package smoke test with Z3 on Ruby 3.3, 3.4, 4.0 and 4.1. These are required checks, and all of them must pass before merging. Use a branch based on current `main`.
- [.github/workflows/oracle-guard.yml](.github/workflows/oracle-guard.yml) fails a pull request that removes or weakens contracts, `--expect` proofs, property tests, or the verification limits. A maintainer can override a specific change with the `oracle-guard-override` label.
- Treat contracts as human-owned specifications. Do not remove or weaken contracts, `--expect` entries, property tests or other verification checks to make a change pass. If a failure appears, fix the cause or explain why the specification itself needs to change.
- Submit changes through a pull request to `main`; do not push directly to `main`.
- Write pull request titles, descriptions, comments and commit messages for reviewers: what changed, where, why, and how it was verified. Use normal Markdown with real line breaks. Leave out private tracking references, internal process details and generated markers or footers.

## Releases

Do not create or push release tags, publish gems, or trigger a release as part of opening a pull request. A version tag on `main` publishes both gems. Releases are a separate maintainer action described in [docs/release.md](docs/release.md).
