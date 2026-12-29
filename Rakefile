require "rake/testtask"
require "rbconfig"

desc "Compile the runtime visibility hook"
task :compile do
  dlext = RbConfig::CONFIG.fetch("DLEXT")
  built = File.expand_path("ext/trustmark_native/trustmark_native.#{dlext}", __dir__)
  source = File.expand_path("ext/trustmark_native/trustmark_native.c", __dir__)
  next if File.exist?(built) && File.mtime(built) >= File.mtime(source)

  Dir.chdir(File.expand_path("ext/trustmark_native", __dir__)) do
    ruby "extconf.rb"
    sh "make"
  end
end

Rake::TestTask.new do |task|
  task.libs << "lib"
  task.pattern = "test/**/*_test.rb"
end
task test: :compile
desc "Verify Trustmark's own supported implementation helpers"
task :verify_self do
  ruby "-Ilib", "exe/trustmark", "verify",
    "--expect", "Trustmark::Verifier::InternalArithmetic#integer_magnitude",
    "--expect", "Trustmark::Verifier::InternalArithmetic#adjacent_method_index",
    "--expect", "Trustmark::Verifier::InternalArithmetic#solver_deadline_ms",
    "lib/trustmark/verifier/internal_arithmetic.rb"
end
task verify_self: :compile
task default: [:test, :verify_self]
