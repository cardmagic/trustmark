# Changelog

## Unreleased

- Reopening a module that previously used named `module_function` now matches
  plain Ruby when the reopen defines a plain `def`: the module-level copy keeps
  the original method and its contract, while the later instance method is
  public and retains the previous contract unless the reopen declares a new
  one. Adding an explicit `module_function` in the reopen exports the new
  definition and applies the contract that applies to it. This works for
  unsigned and Sorbet-signed methods with optional literals or required
  positional parameters.
- Declaring a contract on an individual object extended with `Trustmark` and
  then defining a singleton method now raises `Trustmark::DeclarationError`
  with a clear message instead of an internal `TypeError`. Extending
  individual objects still succeeds, and singleton methods defined without a
  pending contract remain plain Ruby.

## 0.4.0 (2027-01-01)

Applies to both `trustmark-runtime` and `trustmark`, which are released
together. `trustmark` 0.4.0 requires `trustmark-runtime` 0.4.0.

### Both gems

- Added `Trustmark::Boolean` (`true` or `false` via `===`) for typing Boolean
  inputs and returns at runtime and in static verification
  ([#22](https://github.com/cardmagic/trustmark/pull/22)).
- Named runtime scopes (`Trustmark.scope(:name)`) isolate a library's runtime
  checks from global `Trustmark.enable!` / `require "trustmark"`. Scopes are
  inert by default and toggled independently via `Trustmark.enable!(:name)`,
  `Trustmark.disable!(:name)`, and `Trustmark.enabled?(:name)`
  ([#19](https://github.com/cardmagic/trustmark/pull/19)).
- Stateful runtime contract clauses inside `contract do ... end`
  ([#19](https://github.com/cardmagic/trustmark/pull/19)):
  - `guard { ... }` skips contract and invariant checks for a call when falsy
    (useful for legacy state or subclass-override guards).
  - `snapshot { ... }` captures before-state prior to invoking the method body
    and passes it as the trailing argument (`before` / `before:`) to `ensures`.
  - `runtime_only` explicitly marks a contract as runtime-checked only (mutually
    exclusive with `pure`).
- Class-level `invariant do ... end` declarations with `check { ... }` blocks
  and an optional `guard { ... }` block, raising `Trustmark::InvariantError` on
  violation after any contracted method on the owner returns normally. In
  disabled mode, `invariant` is a no-op and evaluates nothing
  ([#19](https://github.com/cardmagic/trustmark/pull/19)).
- `extend Trustmark` and `extend Trustmark.scope(...)` now forward `included`,
  `prepended`, and `extended` to `super`, so `ActiveSupport::Concern` block
  hooks still run. Invariant lookup also sees later `include`, `prepend`, and
  `extend` of modules that declare invariants
  ([#20](https://github.com/cardmagic/trustmark/pull/20)).
- A pending contract on a singleton method declared in a `class_eval` or
  `module_eval` string that names a file still loads and enforces its contract
  when Trustmark can resolve the source from a named literal, escaped literal,
  interpolated string or heredoc whose declaration is written literally,
  concatenated literals, or a single unconditional earlier local-variable or
  constant assignment whose value is a literal, not reassigned, mutated or
  used unsafely before the eval call, and not shadowed by a block or lambda
  parameter. A declaration assembled by interpolation is not guaranteed to be
  detected. A nested eval chunk that claims the file and line of a named eval
  call is rejected. That rejection is a fail-closed check rather than a
  security boundary: deliberate spoofs, such as a chunk that captures the real
  source string or builds it from a constant, can still load. A pending
  contract followed by `define_singleton_method`,
  another generated singleton method, a singleton method not declared with
  `def self.x` or inside `class << self`, or a singleton declaration in a
  `class_eval` or `module_eval` string that does not name a file or whose
  source cannot be resolved now raises `Trustmark::DeclarationError` at load.
- On Ruby 3.3, a block-form `class_eval` or `module_eval` declaration whose
  block is defined in a file-less script, including a single- or multi-line
  `eval`-created block that names the caller's file and line and is passed
  after the contract, keeps its contract. Detection compares the eval-call
  frame's label with frames beyond the eval call (including past dispatch
  wrappers such as `public_send`), uses source-line ranges, and, when needed,
  checks whether a live `Proc` at that position contains the declared method
  or delegates through an active helper method whose iseq contains it; it does
  not enable any `TracePoint`. A singleton declaration in a file-less
  `class_eval` or `module_eval` string whose source is not a block argument,
  including a string sent through `send`/`public_send` or a helper and a string
  that carries both its own pending contract and the declaration, raises
  `Trustmark::DeclarationError` at load.
- On Ruby 3.3 only, for code loaded with `-e` or from stdin, a block-form
  `class_eval` or `module_eval` that declares its contracted method through an
  indirect helper call may raise `Trustmark::DeclarationError` at load, even
  though the same code loads from a real file or on Ruby 3.4 or later.
  Supported forms include a direct `def self.x` in the block, a plain helper
  call, `send`/`public_send` helper dispatch, a helper that calls another
  helper, a helper defined with `define_method`, an aliased helper,
  `method(:name).call`, and a helper called from a nested block. Load the code
  from a real file or use Ruby 3.4 or later as a workaround.

### trustmark

- Added `trustmark verify --mutate` (`Trustmark::Verifier::Mutator`) to run
  deterministic AST mutations on each Z3-proved method body (operators,
  comparisons, branch conditions, integer/boolean literals, unary helpers, and
  final-expression perturbations) and fail if `ensures` kills zero mutants,
  catching tautological or overly weak postconditions. Side-obligation-only
  counterexamples (`divisor > 0`, `clamp`, callee preconditions) and
  inconclusive/timeout results do not count as postcondition kills
  ([#23](https://github.com/cardmagic/trustmark/pull/23)).
- Packaged the oracle guard as `Trustmark::OracleGuard`
  (`lib/trustmark/oracle_guard.rb`) and exposed `trustmark guard [--base REF]
  [--head REF] [--repo DIR] [--override-label LABEL]` so downstream repositories
  can guard contracts, `invariant` blocks, `--expect` proof inventories
  (`Owner#method` / `Owner.method`), `--mutate` flags, `trustmark guard`
  invocations, property tests, and verification-limit documents in CI
  ([#23](https://github.com/cardmagic/trustmark/pull/23)).
- Expanded the static verifier with `Trustmark::Boolean`, class methods,
  literal defaults/keywords, and compositional same-file helper proofs
  ([#22](https://github.com/cardmagic/trustmark/pull/22)):
  - `Trustmark::Boolean` inputs and returns mapped to SMT-LIB `Bool` (and
    checked for sort alignment with Sorbet `T::Boolean` when a `sig` is
    present). `TrueClass`, `FalseClass`, and `Boolean` redefinitions are
    rejected alongside `Integer`, `Numeric`, `Comparable`, and `Trustmark`.
  - Class and module methods declared via `def self.name` or inside
    `class << self`, named `Owner.method` for `--expect`. Tracks singleton
    definitions and redefinitions separately from instance methods.
  - Optional positional and required/optional keyword parameters with literal
    `Integer` or `Boolean` defaults, plus positional, all-keyword, and mixed
    positional/keyword predicates matching `trustmark-runtime`.
  - Compositional calls to same-file, same-container, same-kind proved helpers
    (verified in topological order via SMT-LIB `define-fun` with mandatory
    proved callee precondition obligations; recursion, cycles, unproved
    helpers, and cross-kind/cross-block calls fail closed).
- Expanded the static verifier's `QF_NIA` Integer expression subset while
  preserving fail-closed soundness
  ([#21](https://github.com/cardmagic/trustmark/pull/21)):
  - Integer division (`/`) and modulo (`%`) with mandatory proved side
    obligations (`divisor > 0`) under accumulated branch and short-circuit path
    conditions, guaranteeing both absence of `ZeroDivisionError` and exact
    agreement between Ruby floor semantics and SMT-LIB `div`/`mod`.
  - Flat `if` / `elsif` / `else` chains (still requiring a trailing `else`).
  - Immutable single-assignment local bindings (`x = expr; ...; result`) in
    method bodies and predicates (reassignment and shadowing are rejected).
  - Pure Integer helper methods: `.zero?`, `.positive?`, `.negative?`, `.abs`,
    `.between?(lo, hi)`, and `.clamp(lo, hi)` (with a mandatory proved
    `lo <= hi` side obligation matching Ruby's `ArgumentError`).
  - Same-file lexical Integer literal constants (`NAME = 8`) defined directly
    inside the same non-root class or module, failing closed on redefinition,
    rebound scope paths, outer/top-level constants, conditional writes,
    non-literal values, dynamic dispatch (`send`/`eval`/`const_set`/
    `remove_const`/`autoload` and symbols/aliases naming them), or ambiguous
    compact paths.
- The static verifier accepts `extend Trustmark.scope(:literal_symbol)`
  alongside `extend Trustmark`, ignores `invariant` blocks and `runtime_only`
  contracts in mixed source files so proved `pure` methods and stateful runtime
  contracts can live in the same file, and fails closed when a contract
  declares both `pure` and `runtime_only`
  ([#19](https://github.com/cardmagic/trustmark/pull/19)).

### Documentation and packaging

- The `trustmark` gem now ships `docs/workflow.md`. The `trustmark-runtime`
  gem now ships `docs/verification.md`, `docs/cli-results.md`,
  `docs/prior-art.md`, and `docs/workflow.md`, so relative links in the
  packaged README and security policy resolve inside each installed gem.

## 0.3.0 (2026-12-29)

Applies to both `trustmark-runtime` and `trustmark`, which are released
together. `trustmark` 0.3.0 requires `trustmark-runtime` 0.3.0.

### Both gems

- Runtime contracts support optional positional parameters and required or
  optional keyword parameters when every default is a literal
  ([#6](https://github.com/cardmagic/trustmark/pull/6)). The full gem and the
  runtime-only gem use the same Ripper-based classifier to decide which
  defaults are literals.
- Contracts support class methods declared with `def self.x` or inside
  `class << self`, including methods with a Sorbet `sig`, and signed
  `module_function` methods with literal defaults
  ([#6](https://github.com/cardmagic/trustmark/pull/6)).

### trustmark

- The verifier remains limited to instance methods with required positional
  Integer parameters. Optional parameters, keyword parameters, and class
  methods are reported as unsupported, not proved.

### Details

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

- Added `docs.json` navigation for the README and verification documentation
  ([#9](https://github.com/cardmagic/trustmark/pull/9)).

### Documentation and examples

- Added a guide to [CLI verification results](https://github.com/cardmagic/trustmark/blob/main/docs/cli-results.md),
  explaining `PROVED`, `COUNTEREXAMPLE`, `UNSUPPORTED`, `VACUOUS`, and
  `UNKNOWN` and their exit statuses, plus a
  [counterexample example](https://github.com/cardmagic/trustmark/blob/main/examples/counterexample.rb)
  ([#13](https://github.com/cardmagic/trustmark/pull/13)). The CLI results guide and counterexample
  example ship in the `trustmark` gem.

## 0.2.0 (2026-12-29)

Published from tag `v0.2.0`.

### trustmark-runtime

- First release of the dependency-free, pure Ruby contract runtime
  ([#8](https://github.com/cardmagic/trustmark/pull/8)). With
  `require "trustmark-runtime"`, declarations are inert by default: no
  contract block runs, no method is wrapped, and neither Prism nor Z3 is
  loaded. Call `Trustmark.enable!` before loading contracted classes to enable
  checks; `Trustmark.disable!` selects inert mode for later class extensions.
- Existing declarations continue to work when a library switches to
  `trustmark-runtime`.

### trustmark

- Now depends on the exact matching version of `trustmark-runtime` and on
  Prism 1.8+ ([#8](https://github.com/cardmagic/trustmark/pull/8)).
  `require "trustmark"` still enables contract checks by default unless the
  application explicitly chose a mode. Z3 remains a separate installation used
  only for verification.
- The static verifier accepts a Sorbet `sig { ... }` alongside a contract
  ([#5](https://github.com/cardmagic/trustmark/pull/5)). Sorbet types are not
  solver assumptions, and signed methods are proved only for the restricted
  Integer model.

### Both gems

- Runtime contracts coexist with a Sorbet `sig` on the same method
  ([#5](https://github.com/cardmagic/trustmark/pull/5)). Sorbet violations and
  contract violations each raise their own errors. Neither gem requires users to install
  `sorbet-runtime`.

### Details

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
  an alias or `define_method`. A pending contract followed by a singleton
  method raises `Trustmark::DeclarationError` and does not attach to a later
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

- Build, install and smoke-test the exact two gem artifacts on every supported Ruby version.

## 0.1.0 (initial experimental release)

- Executable instance-method contracts: inputs, returns, requires and ensures.
- Optional Z3 verification of a restricted, pure Integer expression model.
- Named proof inventory, non-vacuity check, counterexamples, and fail-closed solver errors/deadlines.
- Runtime contracts do not invoke Z3; verification uses Prism and a separately installed trusted Z3 executable.
- Dogfoods runtime contracts inside the verifier and proves three actual integer helpers in CI; tests Ruby 4.1 alongside 3.3, 3.4, and 4.0.
- Explicit limitations for mutable state, floating-point arithmetic, effects, dynamic Ruby dispatch and native extensions.
