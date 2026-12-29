require_relative "lib/trustmark/version"

Gem::Specification.new do |spec|
  spec.name = "trustmark-runtime"
  spec.version = Trustmark::VERSION
  spec.authors = ["Lucas Carlson"]
  spec.summary = "Dependency-free, opt-in Ruby contract runtime"
  spec.description = "Shared contract DSL for libraries and applications. Checks are disabled by default with no per-call wrappers; opt in before loading contracted classes."
  spec.license = "MIT"
  spec.homepage = "https://github.com/cardmagic/trustmark"
  spec.metadata = {
    "source_code_uri" => spec.homepage,
    "changelog_uri" => "#{spec.homepage}/blob/main/CHANGELOG.md",
    "rubygems_mfa_required" => "true"
  }
  spec.required_ruby_version = ">= 3.3"
  spec.files = %w[
    lib/trustmark-runtime.rb lib/trustmark/runtime.rb lib/trustmark/internal.rb lib/trustmark/sorbet_adapter.rb lib/trustmark/version.rb
    ext/trustmark_native/extconf.rb ext/trustmark_native/trustmark_native.c
    README.md LICENSE CHANGELOG.md SECURITY.md
  ]
  spec.require_paths = ["lib"]
  spec.extensions = ["ext/trustmark_native/extconf.rb"]
end
