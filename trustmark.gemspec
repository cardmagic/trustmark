require_relative "lib/trustmark/version"

Gem::Specification.new do |spec|
  spec.name = "trustmark"
  spec.version = Trustmark::VERSION
  spec.authors = ["Lucas Carlson"]
  spec.summary = "Ruby design by contract: runtime preconditions, postconditions, and bounded Z3 checks"
  spec.description = "Design by contract for Ruby. Declare preconditions, postconditions, and purity above a Ruby method, alongside RBS-inline or Sorbet annotations, and enforce them automatically at runtime. Optionally prove small, pure Integer/Boolean functions in a restricted model with Z3 in CI. Does not prove general Ruby, floating-point behavior, or whole programs."
  spec.license = "MIT"
  spec.homepage = "https://github.com/cardmagic/trustmark"
  spec.metadata = {
    "source_code_uri" => spec.homepage,
    "changelog_uri" => "#{spec.homepage}/blob/main/CHANGELOG.md",
    "documentation_uri" => "#{spec.homepage}/blob/main/docs/agent-quickstart.md",
    "rubygems_mfa_required" => "true"
  }
  spec.required_ruby_version = ">= 3.3"
  spec.files = %w[
    lib/trustmark.rb lib/trustmark/sorbet_source.rb lib/trustmark/verifier.rb
    lib/trustmark/verifier/internal_arithmetic.rb lib/trustmark/verifier/mutator.rb
    lib/trustmark/oracle_guard.rb
    exe/trustmark examples/counts.rb examples/best_label.rb examples/counterexample.rb
    docs/prior-art.md docs/verification.md docs/cli-results.md docs/workflow.md
    README.md LICENSE CHANGELOG.md SECURITY.md
  ]
  spec.bindir = "exe"
  spec.executables = ["trustmark"]
  spec.require_paths = ["lib"]
  spec.add_dependency "trustmark-runtime", "= #{spec.version}"
  spec.add_dependency "prism", ">= 1.8", "< 3"
  spec.add_development_dependency "sorbet-runtime", ">= 0.5", "< 1"
end
