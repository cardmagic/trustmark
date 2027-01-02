require_relative "lib/trustmark/version"

Gem::Specification.new do |spec|
  spec.name = "trustmark-runtime"
  spec.version = Trustmark::VERSION
  spec.authors = ["Lucas Carlson"]
  spec.summary = "Dependency-free, opt-in Ruby runtime contracts: preconditions and postconditions"
  spec.description = "Design by contract for Ruby libraries and applications: declare preconditions and postconditions above methods. Dependency-free runtime contract checks are disabled by default with no per-call wrappers; opt in before loading contracted classes."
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
    lib/trustmark-runtime.rb lib/trustmark/runtime.rb lib/trustmark/internal.rb lib/trustmark/method_shape.rb lib/trustmark/sorbet_adapter.rb lib/trustmark/version.rb
    docs/prior-art.md docs/verification.md docs/cli-results.md docs/workflow.md
    README.md LICENSE CHANGELOG.md SECURITY.md
  ]
  spec.require_paths = ["lib"]
end
