defmodule BeamJQ.DecimalInputLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Decimal

  laws "decimal source normalization" do
    postlude("decimal_input_laws")
    termination_suffix(&Decimal.drop_leading_zeros/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.digit_tail/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.ascii_prefix/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.parsed_decimal/1, ~LEAN"partial_fixpoint")

    termination_suffix(&Decimal.trim_coefficient_zeros/1, ~LEAN"partial_fixpoint")

    law(short_decimal_arithmetic_reads_the_source_cache(cache),
      ensures: Decimal.arithmetic_value({:decimal, "5", -1, false, cache}) === cache,
      proof: ~LEAN"exact short_cache_from_source_law cache"
    )

    law(literal_parser_matches_decimal_parser(source),
      requires: is_binary(source),
      ensures: Decimal.parse_literal(source) === Decimal.parse(source),
      proof: ~LEAN"exact literal_parser_law source requires"
    )

    law(scanner_acceptance_gives_a_decimal(source),
      requires: is_binary(source) and Decimal.decimal_source?(source),
      ensures:
        case Decimal.parse(source) do
          {:ok, {:decimal, _, _, _, _}} -> true
          _ -> false
        end,
      proof: ~LEAN"exact scanner_acceptance_gives_a_decimal_law source requires"
    )

    law(decimal_source_builds_cache(negative),
      requires: is_boolean(negative),
      ensures:
        {Decimal.parse("0.5"), Decimal.parse(if(negative, do: "-1e-1000", else: "1e-1000")),
         Decimal.parse("4e-1147483647"), Decimal.parse("5e-1147483647")} ===
          {{:ok, {:decimal, "5", -1, false, 0.5}},
           {:ok, {:decimal, "1", -1000, negative, if(negative, do: -0.0, else: 0.0)}},
           {:ok, {:decimal, "0", -1_147_483_646, false, 0.0}},
           {:ok, {:decimal, "1", -1_147_483_646, false, 0.0}}},
      proof: ~LEAN"""
      have choices : negative = Lynx.Term.true ∨ negative = Lynx.Term.false := by
        unfold «decimal_source_builds_cache:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl
      · exact decimal_source_builds_cache_law true
      · exact decimal_source_builds_cache_law false
      """
    )

    law(special_decimal_words_preserve_the_sign_and_reject_nonzero_nan_payloads(explicit_plus),
      requires: is_boolean(explicit_plus),
      ensures:
        {Decimal.parse("-iNfInItY"), Decimal.parse(if(explicit_plus, do: "+INF", else: "INF")),
         Decimal.parse("-sNaN000"), Decimal.parse("sNaN001"), Decimal.parse("infinite"),
         Decimal.parse("inf\n")} ===
          {{:ok, {:decimal, :infinity, 0, true, :negative_infinity}},
           {:ok, {:decimal, :infinity, 0, false, :positive_infinity}}, {:ok, {:number, :nan}},
           :error, :error, :error},
      proof: ~LEAN"""
      have choices : explicit_plus = Lynx.Term.true ∨ explicit_plus = Lynx.Term.false := by
        unfold «special_decimal_words_preserve_the_sign_and_reject_nonzero_nan_payloads:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl
      · exact special_decimal_examples true
      · exact special_decimal_examples false
      """
    )

    law(decimal_grammar_requires_mantissa_digits_and_complete_exponents(uppercase),
      requires: is_boolean(uppercase),
      ensures:
        {Decimal.decimal_source?("+.5E-01"),
         Decimal.decimal_source?(if(uppercase, do: "12.E+2", else: "12.e+2")),
         Decimal.decimal_source?(if(uppercase, do: "1E+", else: "1e+")),
         Decimal.decimal_source?(".e2"), Decimal.decimal_source?("01\n"),
         Decimal.decimal_source?("١")} ===
          {true, true, false, false, false, false},
      proof: ~LEAN"""
      have choices : uppercase = Lynx.Term.true ∨ uppercase = Lynx.Term.false := by
        unfold «decimal_grammar_requires_mantissa_digits_and_complete_exponents:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl
      · exact decimal_syntax_examples true
      · exact decimal_syntax_examples false
      """
    )

    law(exponent_drops_leading_zeros_before_saturating(negative),
      requires: is_boolean(negative),
      ensures:
        {Decimal.parse_exponent(if(negative, do: "-000000000000000", else: "+000000000000000")),
         Decimal.parse_exponent("+10000000000"), Decimal.parse_exponent("-10000000000")} ===
          {0, 1_999_999_998, -1_999_999_998},
      proof: ~LEAN"""
      have choices : negative = Lynx.Term.true ∨ negative = Lynx.Term.false := by
        unfold «exponent_drops_leading_zeros_before_saturating:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl
      · exact normalization_examples true
      · exact normalization_examples false
      """
    )

    law(coefficient_preserves_significant_digits_and_trailing_zeros(digits),
      requires: is_binary(digits),
      ensures:
        {Decimal.coefficient("0012300"), Decimal.coefficient("0000")} === {"12300", "0"} and
          Decimal.coefficient("0" <> digits) === Decimal.coefficient(digits),
      proof: ~LEAN"exact coefficient_examples digits requires"
    )

    law(decimal_components_keep_the_sign_scale_and_cache(cache),
      ensures:
        {Decimal.new("-001.2300E-01", cache), Decimal.new("+001e02", cache),
         Decimal.new("0.00", cache)} ===
          {{:decimal, "12300", -5, true, cache}, {:decimal, "1", 2, false, cache},
           {:decimal, "0", -2, false, cache}},
      proof: ~LEAN"exact decimal_component_examples cache"
    )

    law(decimal_storage_clamps_exponents_and_rounds_at_the_minimum(negative),
      requires: is_boolean(negative),
      ensures:
        {Decimal.parsed_decimal({"0", 1_000_000_000, negative}),
         Decimal.parsed_decimal({"1", 1_000_000_000, false}),
         Decimal.parsed_decimal({"4", -1_147_483_647, true}),
         Decimal.parsed_decimal({"5", -1_147_483_647, false})} ===
          {{:decimal, "0", 999_999_999, negative, if(negative, do: -0.0, else: 0.0)},
           {:decimal, :infinity, 0, false, :positive_infinity},
           {:decimal, "0", -1_147_483_646, true, -0.0},
           {:decimal, "1", -1_147_483_646, false, 0.0}},
      proof: ~LEAN"""
      have choices : negative = Lynx.Term.true ∨ negative = Lynx.Term.false := by
        unfold «decimal_storage_clamps_exponents_and_rounds_at_the_minimum:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl
      · exact decimal_storage_examples true
      · exact decimal_storage_examples false
      """
    )
  end
end
