# Prior art and reuse

- [RDL](https://github.com/tupl-tufts/rdl) implements types and runtime pre/post
  contracts. The published release 2.2.0 dates to 2019; its documentation
  specifies Ruby 2.x support.
- [RTR](https://github.com/mckaz/vmcai-rdl) extends RDL with refinement-based
  Ruby verification via Rosette/Z3. Its repository recommends Ruby versions
  before 2.4. See [Refinement Types for Ruby](https://arxiv.org/abs/1711.09281).
- [contracts.ruby](https://github.com/egonSchiele/contracts.ruby) and
  [ruby_contracts](https://rubygems.org/gems/ruby_contracts) provide runtime
  contracts; their existence argues against a standalone runtime-only product.
- [Rigor](https://rigor.typedduck.fail/manual/19-effect-labels/) already handles
  typed effects and purity alongside RBS, and can read Sorbet annotations.
  Trustmark does not recreate that whole-program effect analysis.
- [ruby-lean](https://samx.io/ruby-lean/) provides an executable Ruby semantics
  and verified type-safety checker, an important foundation for future proofs.

The prototype reuses Prism and Z3 rather than inventing a parser or SMT solver.
It adopts the general refinement/verification approach demonstrated by RTR
without copying the legacy implementation or requiring an unverified Ruby 2.x
stack in Ruby 3.3–4.1 projects. No third-party contracts implementation has
been vendored. The small runtime layer is only the companion to the shared
declaration surface.

Future work beyond the experimental integer model: evaluate Rigor interoperability and a verified Ruby semantics backend; broaden supported constructs and validate their source correspondence. The current release candidate has a Classifier count-transition pilot and cross-version proof and runtime tests.
