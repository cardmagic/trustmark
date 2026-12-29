# frozen_string_literal: true

require "tmpdir"
require "fileutils"

# Shared literal-default table. The full gem and runtime-only load this file
# and must produce identical results for every positional and keyword case.
module LiteralDefaultCases
  ACCEPT = [
    { id: "integer", source: "2", value: 2 },
    { id: "negative_integer", source: "-3", value: -3 },
    { id: "unary_plus", source: "+3", value: 3 },
    { id: "hex_integer", source: "0x10", value: 16 },
    { id: "binary_integer", source: "0b1", value: 1 },
    { id: "underscore_integer", source: "1_000", value: 1000 },
    { id: "string", source: '"s"', value: "s" },
    { id: "symbol", source: ":k", value: :k },
    { id: "nil", source: "nil", value: nil },
    { id: "true", source: "true", value: true },
    { id: "false", source: "false", value: false },
    { id: "empty_array", source: "[]", value: [], fresh: true },
    { id: "empty_hash", source: "{}", value: {}, fresh: true },
    { id: "single_quoted", source: "'q'", value: "q" },
    { id: "percent_q", source: "%q(hi)", value: "hi" },
    { id: "percent_Q", source: "%Q(hi)", value: "hi" },
    { id: "percent_bare_paren", source: "%(hi)", value: "hi" },
    { id: "percent_bare_bracket", source: "%[hi]", value: "hi" },
    { id: "percent_bare_brace", source: "%{hi}", value: "hi" },
    { id: "percent_bare_angle", source: "%<hi>", value: "hi" },
    { id: "escaped_quotes", source: '"a\\"b"', value: "a\"b" },
    { id: "quoted_symbol", source: ':"a b"', value: :"a b" },
    { id: "empty_string", source: '""', value: "" },
    { id: "empty_percent_q", source: "%q()", value: "" },
    { id: "percent_paren", source: "%(x)", value: "x" }
  ].freeze

  NON_ASCII = [
    { id: "inside_e_acute", predicate: "|s, t| true", source: 'def sample(s = "éééééé", t = "zz") = [s, t]', value: ["éééééé", "zz"] },
    { id: "before_emoji", predicate: "|s, t, u| true", source: 'def sample(s = "😀😀", t = "zz", u = "ok") = [s, t, u]', value: ["😀😀", "zz", "ok"] },
    { id: "between_cjk", predicate: "|s, t, u| true", source: 'def sample(s = "zz", t = "漢字", u = "ok") = [s, t, u]', value: ["zz", "漢字", "ok"] },
    { id: "keyword_inside", predicate: "|s, t| true", source: 'def sample(s: "éé", t: "zz") = [s, t]', value: ["éé", "zz"] },
    { id: "keyword_before_cjk", predicate: "|s, t| true", source: 'def sample(s: "漢字", t: "ok") = [s, t]', value: ["漢字", "ok"] }
  ].freeze

  REJECT = [
    { id: "call", source: "foo" },
    { id: "constant", source: "FOO" },
    { id: "interpolation", source: '"#{1}"' },
    { id: "symbol_interpolation", source: ':"#{1}"' },
    { id: "xstring", source: "`echo hi`" },
    { id: "regexp", source: "/x/" },
    { id: "heredoc", source: :heredoc },
    { id: "range", source: "1..2" },
    { id: "float", source: "1.5" },
    { id: "array", source: "[1]" },
    { id: "hash", source: "{a: 1}" },
    { id: "percent_Q_interpolation", source: '%Q(hi#{1})' },
    { id: "character", source: "?a" },
    { id: "percent_symbol", source: "%s(k)" },
    { id: "percent_words", source: "%w[a]" },
    { id: "percent_symbols", source: "%i[a]" },
    { id: "rational", source: "1r" },
    { id: "imaginary", source: "1i" },
    { id: "empty_percent_words", source: "%w[]" },
    { id: "empty_percent_symbols", source: "%i[]" },
    { id: "percent_words_capital", source: "%W[a]" },
    { id: "percent_symbols_capital", source: "%I[a]" },
    { id: "empty_percent_words_capital", source: "%W[]" },
    { id: "empty_percent_symbols_capital", source: "%I[]" }
  ].freeze

  ENCODINGS = [
    { id: "ascii_8bit", header: "# encoding: ascii-8bit\n", encoding: "ASCII-8BIT", frozen: false },
    { id: "us_ascii", header: "# coding: us-ascii\n", encoding: "US-ASCII", frozen: false },
    { id: "utf_8", header: "# encoding: utf-8\n", encoding: "UTF-8", frozen: false },
    { id: "emacs_ascii_8bit", header: "# -*- encoding: ascii-8bit -*-\n", encoding: "ASCII-8BIT", frozen: false },
    { id: "vim_ascii_8bit", header: "# vim: set fileencoding=ascii-8bit :\n", encoding: "ASCII-8BIT", frozen: false },
    { id: "ascii_8bit_frozen", header: "# encoding: ascii-8bit\n# frozen_string_literal: true\n", encoding: "ASCII-8BIT", frozen: true },
    { id: "us_ascii_frozen", header: "# coding: us-ascii\n# frozen_string_literal: true\n", encoding: "US-ASCII", frozen: true },
    { id: "utf_8_frozen", header: "# encoding: utf-8\n# frozen_string_literal: true\n", encoding: "UTF-8", frozen: true }
  ].freeze

  LAYOUT = [
    { id: "spaced_minus", source: "def sample(a = - 3) = a", value: -3 },
    { id: "spaced_plus", source: "def sample(a = + 3) = a", value: 3 },
    { id: "multiline_string", source: "def sample(a = \"x\n  y\") = a", value: "x\n  y" },
    { id: "keyword_next_line", source: "def sample(a:\n      \"x\") = a", value: "x", keyword: true },
    { id: "default_next_line", source: "def sample(a =\n      4) = a", value: 4 },
    { id: "comment_between", source: "def sample(a = 1, # between\n               b = 2) = [a, b]", value: [1, 2], predicate: "|a, b| true" }
  ].freeze

  module_function

  def results
    Dir.mktmpdir("trustmark-literal-defaults") do |dir|
      table = {}
      ACCEPT.each do |entry|
        table["positional/#{entry[:id]}"] = accept(dir, entry, :positional)
        table["keyword/#{entry[:id]}"] = accept(dir, entry, :keyword)
      end
      REJECT.each do |entry|
        table["positional/#{entry[:id]}"] = reject(dir, entry, :positional)
        table["keyword/#{entry[:id]}"] = reject(dir, entry, :keyword)
      end
      table["keyword/probe"] = keyword_probe(dir)
      NON_ASCII.each do |entry|
        table["nonascii/#{entry[:id]}"] = non_ascii(dir, entry)
      end
      LAYOUT.each do |entry|
        table["layout/#{entry[:id]}"] = layout(dir, entry)
      end
      ENCODINGS.each do |entry|
        table["encoding/#{entry[:id]}"] = encoding(dir, entry)
      end
      table
    end
  end

  def accept(dir, entry, shape)
    path = File.join(dir, "#{shape}_#{entry[:id]}.rb")
    File.write(path, class_source(entry, shape))
    load path
    receiver = Object.const_get(class_name(entry, shape)).new
    first = receiver.sample
    second = receiver.sample
    outcome = { "status" => "accept", "value" => first.is_a?(Array) || first.is_a?(Hash) ? first.dup : first }
    if entry[:fresh]
      outcome["fresh"] = !first.equal?(second) && first == entry[:value] && second == entry[:value]
      first << :mutated if first.is_a?(Array)
      first[:mutated] = true if first.is_a?(Hash)
      outcome["isolated"] = receiver.sample == entry[:value]
    end
    outcome
  rescue Exception => error
    { "status" => "error", "class" => error.class.name, "message" => error.message }
  ensure
    name = class_name(entry, shape)
    Object.send(:remove_const, name) if Object.const_defined?(name)
  end

  def reject(dir, entry, shape)
    path = File.join(dir, "#{shape}_#{entry[:id]}.rb")
    File.write(path, class_source(entry, shape))
    load path
    { "status" => "accepted" }
  rescue Trustmark::DeclarationError => error
    { "status" => "reject", "message" => error.message }
  rescue Exception => error
    { "status" => "error", "class" => error.class.name, "message" => error.message }
  ensure
    name = class_name(entry, shape)
    Object.send(:remove_const, name) if Object.const_defined?(name)
  end

  def non_ascii(dir, entry)
    name = "LiteralDefaultNonAscii#{entry[:id].split("_").map(&:capitalize).join}"
    path = File.join(dir, "nonascii_#{entry[:id]}.rb")
    File.write(path, <<~RUBY)
      class #{name}
        extend Trustmark
        contract { requires { #{entry[:predicate]} } }
        #{entry[:source]}
      end
    RUBY
    load path
    { "status" => "accept", "value" => Object.const_get(name).new.sample }
  rescue Exception => error
    { "status" => "error", "class" => error.class.name, "message" => error.message }
  ensure
    Object.send(:remove_const, name) if name && Object.const_defined?(name)
  end

  def layout(dir, entry)
    name = "LiteralDefaultLayout#{entry[:id].split("_").map(&:capitalize).join}"
    path = File.join(dir, "layout_#{entry[:id]}.rb")
    predicate = entry[:predicate] || (entry[:keyword] ? "|a:| true" : "|a| true")
    File.write(path, <<~RUBY)
      class #{name}
        extend Trustmark
        contract { requires { #{predicate} } }
        #{entry[:source]}
      end
    RUBY
    load path
    { "status" => "accept", "value" => Object.const_get(name).new.sample }
  rescue Exception => error
    { "status" => "error", "class" => error.class.name, "message" => error.message }
  ensure
    Object.send(:remove_const, name) if name && Object.const_defined?(name)
  end

  def encoding(dir, entry)
    name = "LiteralDefaultEncoding#{entry[:id].split("_").map(&:capitalize).join}"
    path = File.join(dir, "encoding_#{entry[:id]}.rb")
    File.write(path, <<~RUBY)
      #{entry[:header]}class #{name}
        def plain(s = "abc") = [s.encoding.name, s.frozen?]
        extend Trustmark
        contract { requires { |s| true } }
        def sample(s = "abc") = [s.encoding.name, s.frozen?]
      end
    RUBY
    load path
    receiver = Object.const_get(name).new
    plain = receiver.plain
    contracted = receiver.sample
    {
      "status" => "accept",
      "plain" => plain,
      "contracted" => contracted,
      "encoding" => contracted[0],
      "frozen" => contracted[1]
    }
  rescue Exception => error
    { "status" => "error", "class" => error.class.name, "message" => error.message }
  ensure
    Object.send(:remove_const, name) if name && Object.const_defined?(name)
  end

  def keyword_probe(dir)
    path = File.join(dir, "keyword_probe.rb")
    File.write(path, <<~RUBY)
      class LiteralDefaultKeywordProbe
        extend Trustmark
        contract { requires { |x:, y:, z:, n:, t:, f:, a:, h:| true } }
        def lits(x: 2, y: "s", z: :k, n: nil, t: true, f: false, a: [], h: {})
          [x, y, z, n, t, f, a, h]
        end
      end
    RUBY
    load path
    { "status" => "accept", "value" => LiteralDefaultKeywordProbe.new.lits }
  rescue Exception => error
    { "status" => "error", "class" => error.class.name, "message" => error.message }
  ensure
    Object.send(:remove_const, :LiteralDefaultKeywordProbe) if Object.const_defined?(:LiteralDefaultKeywordProbe)
  end

  def class_name(entry, shape)
    "LiteralDefault#{shape.to_s.capitalize}#{entry[:id].split("_").map(&:capitalize).join}"
  end

  def class_source(entry, shape)
    parameter = shape == :keyword ? "a: #{default_source(entry)}" : "a = #{default_source(entry)}"
    body = if entry[:source] == :heredoc
      <<~RUBY
        class #{class_name(entry, shape)}
          extend Trustmark
          contract { requires { |a| true } }
          def sample(#{shape == :keyword ? "a:" : "a ="} <<~TEXT)
            hi
          TEXT
            a
          end
        end
      RUBY
    else
      <<~RUBY
        class #{class_name(entry, shape)}
          extend Trustmark
          contract { requires { |a| true } }
          def sample(#{parameter})
            a
          end
        end
      RUBY
    end
    body
  end

  def default_source(entry)
    entry[:source]
  end
end
