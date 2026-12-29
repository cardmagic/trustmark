# First release handoff (maintainer only)

This is a local release candidate. Planned repository: `cardmagic/trustmark` (confirm ownership/name before publishing; update metadata if a different owner is chosen). No tag, remote, RubyGems registration or credential exists yet for this candidate.

1. Run `bundle exec rake`, `bash script/package-smoke.sh`, and `actionlint`. Confirm `trustmark` name is still available through RubyGems before publication.
2. Create the public repository, enable private vulnerability reporting, set `main` protection, and publish the reviewed commit. Require CI on main. Check actual GitHub-hosted CI passes for Ruby 3.3/3.4/4.0/4.1.
3. Create a restricted GitHub environment named `rubygems-release` with required maintainer review and only the `main` branch allowed. Configure a pending trusted publisher for gem `trustmark` on RubyGems with the exact owner/repository, workflow `publish.yml` and environment `rubygems-release`. Set `RUBYGEMS_OWNER_ID` repository variable to the numeric RubyGems owner ID (not an API token). See [RubyGems Trusted Publishing](https://guides.rubygems.org/trusted-publishing/).
4. Manually run Publish to RubyGems from main, supplying exact version `0.1.0`. It reruns the reusable CI tests and package smoke, then publishes the identical tested Ruby 4.0-built artifact only after environment approval. No static API key is used. Protect and review the workflow and pinned action commits before approving.
5. Verify the RubyGems version, clean consumer install, runtime without Z3 and CLI with Z3. Create the signed `v0.1.0` tag and GitHub release for the exact published commit. If published code has an issue, publish a corrected version rather than rewriting history.

An actual OIDC release and hosted Linux CI cannot be verified until the repository and pending publisher exist. Do not present a local green build as published or claim proof of arbitrary Ruby.

## Local validation evidence

- Ruby 3.3.6, 3.4.7, 4.0.10 and 4.1.0: 46 tests and 373 assertions each; no failures/errors/skips.
- Prism 1.8.2 explicitly activated: same 46 tests and 373 assertions; no failures/errors/skips.
- 24 finite-domain contracts checked against every one of seven concrete Ruby inputs, plus mutation, unsupported syntax, dispatch assumption, proof inventory, malformed solver and timeout regressions.
- Each Ruby version built and installed the actual gem in an isolated temporary gem home; runtime with no Z3 on PATH passed, CLI with Z3 proved two example helpers and three internal verifier helpers, CLI without Z3 and runtime-only verification both failed closed.
- Three direct production verifier helpers prove their integer invariants. Each mutated implementation yields a counterexample. Additional runtime contracts check sort identity, result status inventory, unique parameter names and exact conjunction encoding. Ruby 4.1.0 is available in the pinned upstream action manifest.
- GitHub Actions syntax and shell script lint pass.
- Separate Classifier pilot: real single/batch increment and untrain decrement helpers both proved from production-shaped source; mutations returned counterexamples. Bayes suite 170 tests, 608 assertions, no failures/errors, one preexisting skip. No Classifier dependency has been published.
