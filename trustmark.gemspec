require_relative "lib/trustmark/version"

Gem::Specification.new do |spec|
  spec.name = "trustmark"
  spec.version = Trustmark::VERSION
  spec.authors = ["Lucas Carlson"]
  spec.summary = "Executable Ruby contracts with bounded formal verification"
  spec.description = "Declare preconditions, postconditions, and purity above a Ruby method. Optionally prove supported integer functions with Z3."
  spec.license = "MIT"
  spec.required_ruby_version = ">= 3.3"
  spec.files = Dir["lib/**/*.rb", "exe/*", "sig/**/*.rbs", "examples/*.rb", "docs/*.md", "README.md", "LICENSE"]
  spec.bindir = "exe"
  spec.executables = ["trustmark"]
  spec.require_paths = ["lib"]
  spec.add_dependency "prism", ">= 1.8", "< 3"
end
