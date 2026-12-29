# Security and correctness

Trustmark 0.1 is an experimental verifier, not a security sandbox or a general Ruby correctness certificate. See [verification assumptions](docs/verification.md). A false proof is a correctness bug: report it privately via the repository's Security Advisories when available, including a minimal reproducer, Ruby/Prism/Z3 versions, and the observed proof result. Do not include secrets or customer data. Do not use Trustmark as the sole safeguard for security-critical decisions.

Use trusted dependencies, a trusted Z3 executable, and trusted contract source. The verifier parses source rather than executing it; the runtime DSL executes ordinary Ruby predicates. Proof invocations have solver and wall-clock limits, not an adversarial input/resource sandbox.
