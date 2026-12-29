# Changelog

## Unreleased

- Runtime contracts can sit on the same method as a Sorbet `sig`, in either
  `extend` order and with Sorbet runtime checks enabled or disabled. A Sorbet
  type violation still raises Sorbet's error; a contract violation still raises
  `Trustmark::PreconditionError` or `Trustmark::PostconditionError`.
- Contract wrappers live in the dependency-free runtime gem. The wrapper is the
  owner's own method entry and calls the stored implementation.
  Disabled runtime mode still installs no wrapper and no TracePoint.
- Runtime-only signed contracts recover parameters from the original method.
  If Sorbet has already replaced that method and the original parameters were
  not captured, the contract raises `Trustmark::DeclarationError`. The full gem
  can also recover those parameters from method source with Prism.
- The static verifier accepts a `sig` declaration between `contract` and `def`.
  Sorbet types are not treated as solver assumptions. The verifier proves a
  signed method only when the sig types are `Integer`.
- `sorbet-runtime` is a development dependency only.
- An alias of a contracted method runs the same contract, matching a direct call.
- Contract dispatch keeps the owner and the captured implementation in the
  wrapper. It does not use `ObjectSpace._id2ref`, which Ruby 4.1 removed.
  An alias keeps the implementation it captured. A later redefinition stores
  only the current implementation on the owner.
- A contracted method receives the caller's block as the same Proc, with the
  same arity and the same `instance_eval` behavior.
- The wrapper is a `define_method` entry, so `source_location` and
  `parameters` describe that wrapper rather than the original `def`.
- Trustmark only wraps a method that has a contract on that owner. A signed
  or unsigned override with no contract keeps its own body and its Sorbet
  check. A user-defined singleton method is left unchanged when a private
  instance method of the same name has a contract. A bare `module_function`
  keeps the contract on the public module method when that method also has a
  Sorbet `sig`.
- A wrapper proc keeps only the current implementation.
- A pending contract attaches to the next method added on that owner, including
  an alias or `define_method`. A pending contract followed by a class method
  attaches to that class method and does not attach to a later instance
  method. Signed parameter names do not collide with Trustmark locals. The
  runtime accepts Sorbet types such as `T.proc.void` and `void` returns.
- A Sorbet `sig` on a contracted method is rejected only when a prepended
  module defines that method. If the module is prepended after the definition,
  the rejection happens on the next call.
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
  within the enclosing class or module body. Signed definitions inside
  `class_eval` or `module_eval` strings load as plain signed contracts.
- Runtime contracts support optional positional parameters and required or
  optional keyword parameters when every default is a literal. Predicates see
  the bound values, including defaults. A non-literal default raises
  `Trustmark::DeclarationError`. Rest, post-required, destructured, and
  `**nil` parameters are still rejected.
- Contracts on class methods (`def self.x` and `class << self`) are enforced
  and can sit beside a Sorbet `sig`. A class-method contract does not attach
  to a later instance method. A class method with no contract is left
  unchanged.
- The verifier still proves only the required-positional Integer model.
  Optional parameters, keyword parameters, and class methods are reported
  unsupported rather than proved.
- A class method and an instance method with the same name keep separate
  contracts. Redefining either one does not reuse the other method's
  implementation. Interpolated strings and symbols, xstrings, and regular
  expressions are rejected as defaults. Postcondition predicates may take
  positional parameters followed by keyword parameters.
- The full gem and runtime-only mode accept the same literal defaults,
  including `nil`, `true`, `false`, quoted strings, `%(x)`, quoted symbols,
  and integer spellings such as `+3`, `-3`, `0x10`, `0b1`, and `1_000`.
  Disabled mode still defines `contract` on the singleton class, so a
  `class << self` contract loads when checks are off. String defaults follow
  the file's `frozen_string_literal` setting, including the Emacs form.
  Character literals, `%s`, `%w`, `%W`, `%i`, and `%I` (including empty
  `%w[]`, `%W[]`, `%i[]`, and `%I[]`), rationals, and imaginaries are
  rejected on both load paths. String defaults use the source encoding
  magic comment.
  Both load paths use the same runtime classifier. A pending contract on
  an alias recovers literal defaults from the original definition.
  The wrapper binds the recovered value. It does not splice default source
  into generated code. A heredoc default raises
  `Trustmark::DeclarationError`. Runtime-only default recovery uses byte
  offsets, so non-ASCII text earlier on the line does not change a later
  default. A keyword predicate is accepted only when the method declares
  those keywords.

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
