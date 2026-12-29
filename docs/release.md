# Release

RubyGems publication is separate from source pushes. A pushed `vX.Y.Z` tag triggers `.github/workflows/publish.yml`: it runs the reusable CI matrix, checks that the tagged commit is on `main` and the tested gem name and version match the tag, then publishes that artifact via RubyGems Trusted Publishing. No static RubyGems API key is used.

Before the first release, configure a pending publisher for `trustmark` on RubyGems for `cardmagic/trustmark`, workflow `publish.yml`, environment `rubygems-release`; set the non-secret `RUBYGEMS_OWNER_ID` GitHub environment variable to the RubyGems owner ID. Restrict the environment and protect release tags. Verify the publisher configuration and hosted CI before pushing a release tag. A tag is a publication request; do not reuse a published version.

1. Update the version and changelog, run `bundle exec rake`, `bash script/package-smoke.sh`, and `actionlint`, and merge the reviewed changes to `main`.
2. Tag the reviewed main commit as `vX.Y.Z` matching the gem version and push the tag. Monitor the publish workflow and verify the version on RubyGems. If publication fails, inspect the run before retrying; RubyGems versions cannot be overwritten.

The OIDC release path has not been verified until a real publication succeeds. Do not present a local green build as published or claim proof of arbitrary Ruby.

## Local validation evidence

- Ruby 3.3.6, 3.4.7, 4.0.10 and 4.1.0: 46 tests and 373 assertions each; no failures/errors/skips.
- Prism 1.8.2 explicitly activated: same 46 tests and 373 assertions; no failures/errors/skips.
- 24 finite-domain contracts checked against every one of seven concrete Ruby inputs, plus mutation, unsupported syntax, dispatch assumption, proof inventory, malformed solver and timeout regressions.
- Each Ruby version built and installed the actual gem in an isolated temporary gem home; runtime with no Z3 on PATH passed, CLI with Z3 proved two example helpers and three internal verifier helpers, CLI without Z3 and runtime-only verification both failed closed.
- Three direct production verifier helpers prove their integer invariants. Each mutated implementation yields a counterexample. Additional runtime contracts check sort identity, result status inventory, unique parameter names and exact conjunction encoding. Ruby 4.1.0 is available in the pinned upstream action manifest.
- GitHub Actions syntax and shell script lint pass.
- Separate Classifier pilot: real single/batch increment and untrain decrement helpers both proved from production-shaped source; mutations returned counterexamples. Bayes suite 170 tests, 608 assertions, no failures/errors, one preexisting skip. No Classifier dependency has been published.
