# Changelog

## Unreleased

- Runtime contracts can sit on the same method as a Sorbet `sig`, in either
  `extend` order and with Sorbet runtime checks enabled or disabled. A Sorbet
  type violation still raises Sorbet's error; a contract violation still raises
  `Trustmark::PreconditionError` or `Trustmark::PostconditionError`.
- Contract wrappers live in the dependency-free runtime gem. They are installed
  in a module prepended to the owner and call the current implementation.
  Disabled runtime mode still installs no wrapper and no TracePoint.
- Runtime-only signed contracts recover parameters from the original method.
  If Sorbet has already replaced that method and the original parameters were
  not captured, the contract raises `Trustmark::DeclarationError`. The full gem
  can also recover those parameters from method source with Prism.
- The static verifier accepts a `sig` declaration between `contract` and `def`.
  Sorbet types are not treated as solver assumptions. The verifier proves a
  signed method only when the sig types are `Integer`.
- `sorbet-runtime` is a development dependency only.
- `alias_method` captures the owner's implementation. The contract applies to
  the original method, not the alias.
- A `class_eval` string redefinition of a signed method runs the new body.
  `class_eval { private; def hidden = 1 }` keeps `hidden` private.
- Bare `private`, `protected`, and `module_function` keep Ruby's own default
  visibility. They do not carry into a later reopen, `class_eval`, or
  `define_method`. Named visibility calls accept symbols, strings, and arrays.
  Contract wrappers live on the owner, so Ruby applies visibility to the
  wrapper directly. Both gems stay pure Ruby.
- Signed and unsigned contracts reject destructured, argument-forwarding, and
  `**nil` parameter shapes with the documented `Trustmark::DeclarationError`
  instead of raising `NoMethodError`, and signed parameter source recovery stays
  within the enclosing class or module body. Sorbet signatures whose type
  expressions contain calls such as `T.proc.void`, and signed definitions inside
  `class_eval` or `module_eval` strings, load as plain signed contracts.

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
