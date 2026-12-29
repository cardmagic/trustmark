#!/usr/bin/env bash
# Build and exercise the distribution, not files in the source checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
ruby_bin=$(command -v ruby)
version=$("$ruby_bin" -Ilib -rtrustmark/version -e 'print Trustmark::VERSION')
mkdir -p pkg
gem_file="$root/pkg/trustmark-$version.gem"
gem build trustmark.gemspec --output "$gem_file"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
original_gem_path=$("$ruby_bin" -rrubygems -e 'print Gem.path.join(File::PATH_SEPARATOR)')
export GEM_HOME="$tmp/gems"
export GEM_PATH="$GEM_HOME:${TRUSTMARK_DEPENDENCY_GEM_PATH:-$original_gem_path}:$original_gem_path"
unset RUBYLIB RUBYOPT BUNDLE_GEMFILE BUNDLE_BIN_PATH
# No new dependencies are installed by this smoke; CI bundle install provides Prism.
gem install --local --ignore-dependencies --no-document --install-dir "$GEM_HOME" "$gem_file"
installed="$GEM_HOME/gems/trustmark-$version"
cd "$tmp"
PATH=/nonexistent "$ruby_bin" -e 'require "trustmark"; raise "wrong gem location" unless File.realpath(Gem.loaded_specs.fetch("trustmark").full_gem_path) == File.realpath(ARGV.fetch(0)); require File.join(ARGV.fetch(0), "examples/counts"); raise "wrong runtime result" unless TrainingCounts.new.train(1, 2) == 3; begin; TrainingCounts.new.train(-1, 2); raise "missing check"; rescue Trustmark::PreconditionError; end' "$installed"
"$ruby_bin" "$GEM_HOME/bin/trustmark" --version
"$ruby_bin" "$GEM_HOME/bin/trustmark" verify --expect 'TrainingCounts#train' --expect 'TrainingCounts#untrain' "$installed/examples/counts.rb"
"$ruby_bin" "$GEM_HOME/bin/trustmark" verify \
  --expect 'Trustmark::Verifier::InternalArithmetic#integer_magnitude' \
  --expect 'Trustmark::Verifier::InternalArithmetic#adjacent_method_index' \
  --expect 'Trustmark::Verifier::InternalArithmetic#solver_deadline_ms' \
  "$installed/lib/trustmark/verifier/internal_arithmetic.rb"
if "$ruby_bin" "$GEM_HOME/bin/trustmark" verify "$installed/examples/best_label.rb"; then
  echo 'Runtime-only example incorrectly verified' >&2
  exit 1
fi
if PATH=/nonexistent "$ruby_bin" "$GEM_HOME/bin/trustmark" verify "$installed/examples/counts.rb"; then
  echo 'Missing solver incorrectly verified' >&2
  exit 1
fi
"$ruby_bin" -rdigest -e 'puts "SHA256 #{Digest::SHA256.file(ARGV[0])}  #{File.basename(ARGV[0])}"' "$gem_file"
