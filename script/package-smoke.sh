#!/usr/bin/env bash
# Build and exercise the distribution, not files in the source checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
ruby_bin=$(command -v ruby)
version=$("$ruby_bin" -Ilib -rtrustmark/version -e 'print Trustmark::VERSION')
mkdir -p pkg
gem_file="$root/pkg/trustmark-$version.gem"
runtime_file="$root/pkg/trustmark-runtime-$version.gem"
gem build trustmark-runtime.gemspec --output "$runtime_file"
gem build trustmark.gemspec --output "$gem_file"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$runtime_file" "$gem_file" "$tmp/"
(cd "$tmp" && "$ruby_bin" "$root/script/verify-release-gems.rb" "v$version")
original_gem_path=$("$ruby_bin" -rrubygems -e 'print Gem.path.join(File::PATH_SEPARATOR)')
export GEM_HOME="$tmp/gems"
export GEM_PATH="$GEM_HOME"
unset RUBYLIB RUBYOPT BUNDLE_GEMFILE BUNDLE_BIN_PATH
# Prove a standalone consumer can install just the runtime, without the
# verifier, any external dependency, or Z3. Do not use checkout source files.
gem install --local --no-document --install-dir "$GEM_HOME" "$runtime_file"
cd "$tmp"
PATH=/nonexistent "$ruby_bin" -e '
  require "trustmark-runtime"
  spec = Gem.loaded_specs.fetch("trustmark-runtime")
  raise "runtime gem has dependencies" unless spec.runtime_dependencies.empty?
  raise "wrong runtime path" unless File.realpath(spec.full_gem_path) == File.realpath(ARGV.fetch(0))
  raise "full Trustmark is installed" unless Gem::Specification.find_all_by_name("trustmark").empty?
  class Consumer
    extend Trustmark
    contract { raise "inert mode evaluated the block" }
    def count(x) = x + 1
  end
  raise "wrapped method" unless Consumer.instance_method(:count).parameters == [[:req, :x]]
  raise "wrong result" unless Consumer.new.count(1) == 2
  Trustmark.enable!
  class CheckedConsumer
    extend Trustmark
    contract { requires { |x| x > 0 } }
    def count(x) = x + 1
  end
  raise unless CheckedConsumer.new.count(1) == 2
  begin
    CheckedConsumer.new.count(0)
    raise "missing runtime check"
  rescue Trustmark::PreconditionError
  end
  raise "verifier loaded" if defined?(Trustmark::Verifier) || defined?(Prism)
' "$GEM_HOME/gems/trustmark-runtime-$version"
# Sorbet smoke must run. Locate sorbet-runtime from the consumer gem path or
# install it into the isolated gem home. A missing gem is a hard failure.
locate_sorbet_runtime() {
  GEM_PATH="$GEM_HOME:$original_gem_path" "$ruby_bin" -e 'gem "sorbet-runtime"' >/dev/null 2>&1
}
if ! locate_sorbet_runtime; then
  echo "sorbet-runtime not found; installing it for the Sorbet smoke"
  if ! gem install sorbet-runtime --no-document --install-dir "$GEM_HOME"; then
    echo "package smoke failed: could not install sorbet-runtime" >&2
    exit 1
  fi
fi
if ! locate_sorbet_runtime; then
  echo "package smoke failed: sorbet-runtime is required for the Sorbet smoke" >&2
  exit 1
fi
echo "Sorbet smoke: running runtime-only signed contract"
cat > "$tmp/runtime_signed.rb" <<'RUBY'
  require "trustmark-runtime"
  require "sorbet-runtime"
  Trustmark.enable!
  klass = Class.new do
    extend Trustmark
    extend T::Sig
    contract { requires { |x| x > 0 } }
    sig { params(x: Integer).returns(Integer) }
    def count(x) = x + 1
  end
  raise unless klass.new.count(1) == 2
  begin
    klass.new.count(0)
    raise "missing runtime check"
  rescue Trustmark::PreconditionError
  end
  raise "verifier loaded" if defined?(Trustmark::Verifier) || defined?(Prism)
  puts "Sorbet smoke: runtime-only signed contract passed"
RUBY
GEM_PATH="$GEM_HOME:$original_gem_path" PATH=/nonexistent "$ruby_bin" "$tmp/runtime_signed.rb"
# Now install the full gem. CI bundle install provides Prism; the runtime
# dependency must be satisfied by the artifact we just tested. RubyGems
# local-only install cannot fetch Prism from the external CI gem directory;
# activate the installed gem below (which resolves its declared dependencies).
export GEM_PATH="$GEM_HOME:${TRUSTMARK_DEPENDENCY_GEM_PATH:-$original_gem_path}:$original_gem_path"
gem install --local --ignore-dependencies --no-document --install-dir "$GEM_HOME" "$gem_file"
installed="$GEM_HOME/gems/trustmark-$version"
cd "$tmp"
PATH=/nonexistent "$ruby_bin" -e 'require "trustmark"; raise "wrong gem location" unless File.realpath(Gem.loaded_specs.fetch("trustmark").full_gem_path) == File.realpath(ARGV.fetch(0)); raise "wrong runtime dependency" unless Gem.loaded_specs.fetch("trustmark-runtime").version == Gem.loaded_specs.fetch("trustmark").version; require File.join(ARGV.fetch(0), "examples/counts"); raise "wrong runtime result" unless TrainingCounts.new.train(1, 2) == 3; begin; TrainingCounts.new.train(-1, 2); raise "missing check"; rescue Trustmark::PreconditionError; end' "$installed"
if ! "$ruby_bin" -e 'gem "sorbet-runtime"' >/dev/null 2>&1; then
  echo "package smoke failed: sorbet-runtime is required for the full-gem Sorbet smoke" >&2
  exit 1
fi
echo "Sorbet smoke: running full-gem signed contract"
cat > "$tmp/full_signed.rb" <<'RUBY'
  require "trustmark"
  require "sorbet-runtime"
  klass = Class.new do
    extend Trustmark
    extend T::Sig
    contract { requires { |x| x > 0 } }
    sig { params(x: Integer).returns(Integer) }
    def count(x) = x + 1
  end
  raise unless klass.new.count(1) == 2
  begin
    klass.new.count(0)
    raise "missing runtime check"
  rescue Trustmark::PreconditionError
  end
  puts "Sorbet smoke: full-gem signed contract passed"
RUBY
PATH=/nonexistent "$ruby_bin" "$tmp/full_signed.rb"
"$ruby_bin" "$GEM_HOME/bin/trustmark" --version
"$ruby_bin" "$GEM_HOME/bin/trustmark" verify --expect 'TrainingCounts#train' --expect 'TrainingCounts#untrain' "$installed/examples/counts.rb"
"$ruby_bin" "$GEM_HOME/bin/trustmark" verify --mutate --expect 'TrainingCounts#train' --expect 'TrainingCounts#untrain' "$installed/examples/counts.rb"
"$ruby_bin" -e 'require "trustmark/oracle_guard"; raise "missing OracleGuard" unless defined?(Trustmark::OracleGuard)'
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
"$ruby_bin" -rdigest -e 'ARGV.each { |path| puts "SHA256 #{Digest::SHA256.file(path)}  #{File.basename(path)}" }' "$runtime_file" "$gem_file"
