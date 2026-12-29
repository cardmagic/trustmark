# frozen_string_literal: true

require "rubygems/package"

tag = ARGV.fetch(0)
abort "expected vX.Y.Z tag" unless tag.match?(/\Av[0-9]+\.[0-9]+\.[0-9]+\z/)
version = tag.delete_prefix("v")
names = ["trustmark", "trustmark-runtime"]
expected_files = names.map { |name| "#{name}-#{version}.gem" }.sort
abort "wrong gem filenames" unless Dir["*.gem"].sort == expected_files

specs = expected_files.map { |file| Gem::Package.new(file).spec }
abort "wrong gem inventory/version" unless specs.map(&:name).sort == names && specs.all? { |spec| spec.version.to_s == version }

runtime = specs.find { |spec| spec.name == "trustmark-runtime" }
full = specs.find { |spec| spec.name == "trustmark" }
abort "runtime must have no dependencies" unless runtime.runtime_dependencies.empty?
valid_runtime = full.runtime_dependencies.any? do |dep|
  dep.name == runtime.name && dep.requirement == Gem::Requirement.new("= #{version}")
end
abort "wrong runtime dependency" unless valid_runtime

shared_code = runtime.files.grep(%r{\Alib/}) & full.files.grep(%r{\Alib/})
abort "overlapping runtime and verifier source paths" unless shared_code.empty?
abort "verifier leaked into runtime" if runtime.files.any? { |file| file.start_with?("lib/trustmark/verifier") || file.start_with?("exe/") }
puts "Verified #{expected_files.join(', ')}"
