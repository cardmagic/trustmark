# Changelog

## 0.2.0

- Split into the dependency-free `trustmark-runtime` DSL and full `trustmark` verifier gem.
- Runtime-only consumers default to inert declarations with no per-call wrappers.
- Enable checks before extending Trustmark; the full entrypoint retains checked-by-default behavior.
- Build, install and smoke-test the exact two gem artifacts on every supported Ruby version.

## 0.1.0 (initial experimental release)

- Executable instance-method contracts: inputs, returns, requires and ensures.
- Optional Z3 verification of a restricted, pure Integer expression model.
- Named proof inventory, non-vacuity check, counterexamples, and fail-closed solver errors/deadlines.
- Runtime contracts do not invoke Z3; verification uses Prism and a separately installed trusted Z3 executable.
- Dogfoods runtime contracts inside the verifier and proves three actual integer helpers in CI; tests Ruby 4.1 alongside 3.3, 3.4, and 4.0.
- Explicit limitations for mutable state, floating-point arithmetic, effects, dynamic Ruby dispatch and native extensions.
