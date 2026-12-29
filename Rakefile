require "rake/testtask"
Rake::TestTask.new do |task|
  task.libs << "lib"
  task.pattern = "test/**/*_test.rb"
end
desc "Verify Trustmark's own supported implementation helpers"
task :verify_self do
  ruby "-Ilib", "exe/trustmark", "verify",
    "--expect", "Trustmark::Verifier::InternalArithmetic#integer_magnitude",
    "--expect", "Trustmark::Verifier::InternalArithmetic#adjacent_method_index",
    "--expect", "Trustmark::Verifier::InternalArithmetic#solver_deadline_ms",
    "lib/trustmark/verifier/internal_arithmetic.rb"
end
task default: [:test, :verify_self]
