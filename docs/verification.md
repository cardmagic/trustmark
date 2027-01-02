# Verification model (0.3)

Trustmark uses Prism to parse Ruby, translates a whitelisted expression
subset to SMT-LIB, and asks an external Z3 solver to discharge obligations.
It does not run the source file. Runtime and proof consume the same contract
declaration but use different interpreters.

A proof needs an adjacent instance method and `contract do ... end` in a
lexical class/module with an earlier `extend Trustmark`, explicit `inputs`
mapping required positional parameters to Integer, `returns Integer`,
`pure`, and one or more `ensures` blocks. Preconditions are optional.
A method is eligible for proof only when its declaration window is a
recognized layout: at most one plain `sig { params(...).returns(...) }`,
placed immediately above the contract or between the contract and the
method, with only blank lines, comments, and bare visibility modifiers
between those declarations. `void`, `abstract`, `overridable`, conditional
sigs, `self.sig`, and any other statement in that window make the method
unsupported. Sig types are ignored by the solver; they are not assumptions
and do not replace Trustmark `inputs` or `returns`. The verifier proves a
signed method only when the sig types are `Integer`.
Predicate positional parameters correspond to method arguments; postconditions
have an additional result parameter. The method must be a single modeled
expression. Supported: arbitrary-precision integer literals, arithmetic
`+`, `-`, `*`, unary negation, integer comparisons, typed equality, boolean
operations, and an explicit `if ... else ... end` expression. Nonlinear
arithmetic may be undecidable; solver unknown or timeout is not a proof.

The solver checks the conjunction of input predicates for satisfiability, then
checks the existence of an input satisfying those predicates and violating any
postcondition with the method body substituted for the result. Unsatisfiable
violation query yields PROVED; satisfiable yields COUNTEREXAMPLE with model.
Unsatisfiable preconditions yield VACUOUS. All other results fail the CLI.

See [CLI verification results](cli-results.md) for each result kind with real output and exit statuses.

A PROVED result is an implication, not an unconditional guarantee: declared
input types and `requires` predicates imply the `ensures` predicates in the
modeled semantics. It does not establish callers' preconditions, nor does it
enforce them at runtime. The verifier does not prove arbitrary Ruby callers.
With the inert runtime, an out-of-contract production input can enter the
method unchecked. For critical security, billing, data integrity or external
input requirements, retain always-on validation (ordinary Ruby guards or
database constraints) independently of optional contracts.

Use `--expect 'Owner#method'` once per required proof; the CLI compares the exact proof names across all requested files. Duplicate names, missing or extra proofs fail the command. Owners use lexical `Module::Class#method` notation. Obvious same-file method redefinitions, literal aliases/removals, conflicting generated accessors, refinements and direct redefinitions of model constants or contract hooks are rejected; this does not detect all dynamic or cross-file changes. The independent subprocess wall-clock deadline allows one second beyond the configured Z3 solve timeout for startup/I/O; timeout, unavailable solver and unexpected output are UNKNOWN. Only the trusted local Z3 binary is supported.

The trust boundary includes the parser, translation, solver and modeled
semantics. Integer math is unbounded. Standard Ruby Integer operators, normal
lexical resolution of Integer and Trustmark, and no monkey-patching,
metaprogramming, overrides, refinements, or altered runtime dispatch are
assumed. These are source-level, mathematical model results, not proof
certificates for arbitrary executing Ruby. No verified compiler, Lean proof,
floating-point rounding, arrays/hashes, loops, IO, native extensions, Ruby
exceptions or arbitrary method calls are modeled. A proof is not a promise
of termination or resource availability outside the supported expressions.

A Sorbet `sig` may sit on the same method as a contract. The runtime gem
recovers a signed method's parameters from the original implementation. When
only `trustmark-runtime` is loaded, a signed contract raises
`Trustmark::DeclarationError` if those parameters cannot be recovered without
source parsing. The full gem uses Prism for that recovery. The runtime accepts
real Sorbet types, including `void` returns and `T.proc.void`. The full gem
rejects `abstract`, `override`, and `overridable` at class load. The verifier
still treats a `void` sig as unsupported for proof. A Sorbet `sig` on a
contracted method raises `Trustmark::DeclarationError` when a prepended module
defines that method. If the module is prepended after the method is defined,
the error is raised on the next call. Sig types are not solver assumptions.

When enabled, runtime contracts support required and optional positional
arguments and required and optional keyword arguments. Optional defaults must
be literals: Integer, String, Symbol, nil, true, false, `[]`, or `{}`.
Integer spellings such as `+3`, `-3`, `+ 3`, `- 3`, `0x10`, `0b1`, and
`1_000` are literals. Quoted strings and quoted symbols are literals,
including a double-quoted string that contains a newline and `%(x)`. A default may
appear on the line after `=` or `:`. String defaults use the source file's
encoding magic comment, including Emacs and vim forms, and they follow
`frozen_string_literal` the same way a plain method default does. Character
literals, `%s`, `%w`, `%W`, `%i`, and `%I` (including the empty forms
`%w[]`, `%W[]`, `%i[]`, and `%I[]`), rationals, imaginaries, interpolated
strings and symbols, xstrings, regular expressions, and heredocs are not
literals. The full gem and runtime-only mode classify defaults with the same
stdlib Ripper-based classifier, so they accept and reject the same defaults. A
non-literal default raises `Trustmark::DeclarationError`. Rest, post-required,
destructured, and `**nil` parameters are rejected. Contracts wrap instance
methods, class methods (`def self.x` and methods defined in `class << self`),
and `module_function` methods, including named and bare `module_function`,
when those methods are defined. A signed `module_function` keeps both the
Sorbet check and the contract, and a literal default matches plain Ruby.
Reopening a module that used named `module_function` follows plain Ruby: a
plain `def` in the reopen replaces only the instance method, which is public
and keeps the previous contract unless the reopen declares a new contract;
the existing module-level copy keeps its original method and contract. Adding
an explicit `module_function` in the reopen exports the new definition and
applies the contract that applies to it. These visibility and contract rules
cover unsigned and Sorbet-signed methods with optional literals or required
positional parameters.
A pending contract on `def self.x` or on a method inside `class << self`
still loads when that declaration is written in a `class_eval` string that
names a file. A pending contract followed by `define_singleton_method`, or
by any other singleton method that was not declared with `def self.x` or
inside `class << self`, raises `Trustmark::DeclarationError` at load. Contracts preserve normal return
values and pass the caller's block through unchanged.
A pending contract followed by a singleton method on an individual object
raises `Trustmark::DeclarationError`. Contracts apply only to classes and
modules. Extending an individual object with Trustmark remains supported;
singleton methods defined on such an object without a pending contract stay
plain Ruby.
This named-eval support is limited to source Trustmark can resolve at the call
site: a named literal, escaped literal, interpolated string or heredoc whose
`def self.x` or `class << self` declaration is written literally, concatenated
literals, or a single unconditional earlier local-variable or constant
assignment whose value is a literal and is not reassigned, mutated or used
unsafely before the eval call. The same limit applies to `module_eval`. A
declaration assembled by interpolation is not guaranteed to be detected. Only
the eval call itself can supply the source: a nested eval chunk that claims the
same file and line is rejected. That rejection is a fail-closed check rather
than a security boundary: deliberate spoofs, such as a chunk that captures the
real source string or builds it from a constant, can still load. A pending
contract is also rejected when
followed by a singleton declaration in a `class_eval` or `module_eval` string
that does not name a file or whose source Trustmark cannot resolve; that raises
`Trustmark::DeclarationError` at load.
On Ruby 3.3 only, for code loaded with `-e` or from stdin, a block-form
`class_eval` or `module_eval` that declares its contracted method through an
indirect helper call may raise `Trustmark::DeclarationError` at load, even
though the same code loads from a real file or on Ruby 3.4 or later. Supported
forms include a direct `def self.x` in the block, a plain helper call,
`send`/`public_send` helper dispatch, a helper that calls another helper, a
helper defined with `define_method`, an aliased helper, `method(:name).call`,
and a helper called from a nested block. Load the code from a real file or use
Ruby 3.4 or later as a workaround.
Postconditions get the original argument references, not immutable snapshots
of mutable state. No purity enforcement at runtime, no inherited-contract
subtyping, no automatic instrumentation of subclass overrides, no runtime
security boundary, no RBS/Sorbet inference or plugins yet.
The verifier proves a method only when it is an instance method with required
positional Integer parameters and a body in the Integer model. Optional
parameters, keyword parameters, and class methods are reported unsupported.
A proof is not a claim about general Ruby.
A redefinition within the same owner retains its previous contract unless a
new one is declared. An alias of a contracted method runs that same contract.
Runtime assertions do not prove universal correctness.

Classifier examples: `counts.rb` proves integer count-update properties of a
small standalone model, not the full Classifier implementation.
`best_label.rb` demonstrates runtime checks for real-shaped score selection
and specifically returns UNSUPPORTED from static verification. Bridging actual
Classifier math and PackedArena requires a defined numeric model, structural
proofs for collections and native code, and validated correspondence.

## Self-verification

`rake verify_self` checks the actual `lib/trustmark/verifier/internal_arithmetic.rb`
implementation against the three exact named obligations. It proves that integer
literal magnitudes are nonnegative and preserve the absolute value, that
contract scanning advances exactly one position to the adjacent method, and that
the integer wall-clock budget preserves the configured 1–60,000 ms solver timeout
plus exactly 1,000 ms of grace. The other internal operations have executable
contracts rather than static proofs. Duplicate parameter names are rejected so
a name cannot silently alias two formal inputs. This is not a bootstrapped proof
of the correctness of the entire verifier, and does not replace independent
semantic testing.

## Scoped runtime and stateful runtime clauses

Named scopes (`extend Trustmark.scope(:symbol)`) isolate runtime enforcement
from global `Trustmark.enable!` / `require "trustmark"`. The static verifier
recognizes literal `extend Trustmark.scope(:symbol)` extensions alongside
`extend Trustmark` and rejects dynamic scope arguments as unsupported.

`runtime_only`, `guard`, `snapshot`, and class-level `invariant` blocks are
runtime-only features, never statically proved. Declaring `runtime_only` on a
contract (mutually exclusive with `pure`) allows runtime contracts and
`invariant` blocks to sit in the same file as Z3-proved `pure` helpers while
`trustmark verify` checks the exact `--expect` proof inventory. A file whose
only contracts are `runtime_only` still fails `trustmark verify` with no
verifiable contracts.

## Expanded Integer expression subset

The static verifier additionally supports the following pure Integer constructs
within `QF_NIA`, all checked fail-closed:

- **Integer division (`/`) and modulo (`%`)**: Translated to SMT-LIB `div` and
  `mod` with a mandatory side obligation proving `divisor > 0` under the
  current branch (`if`/`elsif`/`else`) and short-circuit (`&&`/`||`) path
  conditions. Restricting divisors to strictly positive integers prevents
  `ZeroDivisionError` and guarantees exact equivalence between Ruby floor
  division/modulo and SMT-LIB Euclidean `div`/`mod` for negative, zero, and
  positive dividends. Side obligations are enforced for `requires`, method
  bodies, and `ensures`.
- **`elsif` chains**: Arbitrary `if ... elsif ... else ... end` expressions
  terminating in an explicit `else` with matching branch sorts.
- **Immutable local bindings (`let`)**: Zero or more single-assignment
  `name = expr` statements preceding the final expression in a statement block,
  translated to SMT-LIB `let`. Reassigning parameters or outer/earlier locals,
  compound assignments (`+=`), and expression-level assignments are rejected.
- **Pure Integer methods**: `.zero?`, `.positive?`, `.negative?`, `.abs`,
  `.between?(lo, hi)`, and `.clamp(lo, hi)`. Two-argument `.clamp(lo, hi)`
  adds a mandatory side obligation proving `lo <= hi` (matching Ruby's
  `ArgumentError` when `min > max`); Range arguments are unsupported.
- **Lexical Integer literal constants**: Bare constant reads resolving to a
  unique binding of that constant name in the file (a single direct-body
  Integer literal assignment inside the exact same non-root class or module
  body, with no compact `class A::B` path, no other constant, class, or module
  declaration of the same name, and no rebinding of any segment in its scope
  path). Top-level (`Object`) and outer-scope constants are not resolved so
  built-in nested classes and external ancestors can never shadow them. Fails
  closed on redefinition, conditional writes, non-literal expressions, path
  writes (`A::X = ...`), `const_set` / `remove_const` / `autoload`, any `send`
  / `__send__` / `public_send` / `eval` / `class_eval` / `module_eval` /
  `instance_eval`, symbols, strings, aliases, or method lookups naming those
  operations (including `to_sym`, `intern`, `to_proc`, `method` /
  `public_method` / `instance_method` / `public_instance_method`, and dynamic
  `alias`/`alias_method`), and `const_missing`. As with method redefinitions,
  this static scan does not promise detection of arbitrary indirect
  metaprogramming (such as invoking a computed method name via
  `Enumerable#inject` or cross-file constant mutation). `Numeric` and
  `Comparable` redefinitions are also rejected alongside `Integer` and
  `Trustmark`.

## Boolean sort, class methods, defaults, keywords, and helper composition

The static verifier further extends the `QF_NIA` model (superseding the 0.3
single-shape restrictions noted in the historical section above) with:

- **`Trustmark::Boolean` sort**: `inputs` and `returns` accept
  `Trustmark::Boolean` (runtime `true.equal?(value) || false.equal?(value)`),
  mapped to SMT-LIB `Bool`. When a Sorbet `sig` is present, its `Integer` /
  `T::Boolean` types must align with the contract's declared sorts.
  Redefinitions of `TrueClass`, `FalseClass`, and `Boolean` are rejected as
  model violations.
- **Class and module methods (`Owner.method`)**: Pure contracts on
  `def self.name` or inside `class << self` (with an enclosing or inner
  `extend Trustmark` / `extend Trustmark.scope(:sym)`) are verified and
  reported as `Owner.method` for `--expect`. Singleton method redefinitions,
  `def Owner.name`, external `class << Owner`, `define_singleton_method`, and
  `module_function` collisions fail closed.
- **Literal defaults and keyword parameters**: Optional positional parameters
  and required or optional keyword parameters are supported when every default
  is a literal `Integer` (with optional unary `+`/`-`, matching
  `trustmark-runtime`) or `true`/`false` of the declared sort. Predicates may
  bind arguments positionally, all by keyword, or positionally plus by keyword.
  Rest (`*args`), keyword-rest (`**kwargs`), post-required, block, and
  destructured parameters remain unsupported.
- **Compositional same-file proved helpers**: A pure method may call another
  `pure` proved helper declared in the exact same class/module body and kind
  (instance-to-instance or class-to-class) via bare or `self.` calls, including
  filling literal defaults and matching keyword arguments. Helpers are verified
  in topological order and emitted as SMT-LIB `define-fun` definitions, with a
  mandatory side obligation proving the callee's `requires` under the caller's
  path condition. Direct or mutual recursion, unproved helpers, uncontracted
  methods, cross-kind calls, and reopened-class calls fail closed. As with
  built-in Integer operators, helper composition assumes standard dispatch
  without subclass overrides or monkey-patching of the callee.

## Mutation checking and oracle guard

`trustmark verify --mutate` applies deterministic AST mutations to each
`PROVED` method body (arithmetic, comparison, and boolean operators; branch
condition negation; integer and boolean literals; unary helpers; and
final-expression return-value perturbations) and re-verifies each mutant
against the target method and its transitive same-file helpers. A proved method
passes `--mutate` only when at least one mutant produces a postcondition
(`ensures`) counterexample; side-obligation-only counterexamples (`divisor > 0`,
`clamp` bounds, helper preconditions) and inconclusive/timeout solver verdicts
never count as postcondition kills. Equivalent mutants may legitimately survive
and are reported alongside the kill count. Mutation checking catches
tautological or non-constraining postconditions; it does not prove that a
specification is complete.

`trustmark guard` (`Trustmark::OracleGuard`) compares `merge-base(base, head)..head`
in git to detect removed or weakened contracts, added `guard` clauses on
existing contracts or `invariant` blocks, removed or weakened `invariant`
blocks, removed `--expect` entries (`Owner#method` / `Owner.method`), removed
`--mutate` flags or `trustmark guard` invocations, newly added
`Trustmark.disable!` calls, file-level early exits (`return`, `exit`, `exit!`,
`abort`, `__END__`), weakened property tests, and deleted lines in guarded
verification documents. It is a static diff check on git revisions and does not
replace human review of contract intent or dynamic metaprogramming outside its
scanned roots. Adding a new `requires` clause (such as `requires { false }`) is
permitted under the additive-clause rule; use `trustmark verify` to catch
vacuous preconditions on proved methods and human review for runtime-only
contracts. Property-test tracking recognizes Minitest `def` methods (in
`*property*` files or named `*property*`/`*exhaustive*`) and RSpec
`it`/`specify`/`example` blocks with matching file or example names (it does
not trace dynamic skip hooks such as `before { skip }`). Renaming or deleting a
file that declares an `invariant` while simultaneously adding another
`invariant` for the same owner in a second file fails closed to block
decoy-file weakening; separate the rename or apply the override label when
intentional.
