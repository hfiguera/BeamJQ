defmodule BeamJQ.DecimalInputLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Decimal

  @compile {:no_warn_undefined, {Decimal, :parse_exponent, 1}}
  @compile {:no_warn_undefined, {Decimal, :coefficient, 1}}
  @compile {:no_warn_undefined, {Decimal, :decimal_source?, 1}}
  @compile {:no_warn_undefined, {Decimal, :parsed_decimal, 1}}

  laws "decimal source normalization" do
    postlude("decimal_input_laws")
    termination_suffix(&Decimal.drop_leading_zeros/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.digit_tail/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.ascii_prefix/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.parsed_decimal/1, ~LEAN"partial_fixpoint")

    termination_suffix(&Decimal.trim_coefficient_zeros/1, ~LEAN"partial_fixpoint")

    law(short_decimal_arithmetic_reads_the_source_cache(cache),
      expects: Decimal.arithmetic_value({:decimal, "5", -1, false, cache}) === cache,
      proof: ~LEAN"exact short_cache_from_source_law cache"
    )

    law(scanner_acceptance_gives_a_decimal(source),
      requires: is_binary(source) and Decimal.decimal_source?(source),
      expects:
        case Decimal.parse(source) do
          {:ok, {:decimal, _, _, _, _}} -> true
          _ -> false
        end,
      proof: ~LEAN"exact scanner_acceptance_gives_a_decimal_law source requires"
    )

    law(decimal_source_builds_cache(),
      expects:
        {Decimal.parse("0.5"), Decimal.parse("-1e-1000"), Decimal.parse("4e-1147483647"),
         Decimal.parse("5e-1147483647")} ===
          {{:ok, {:decimal, "5", -1, false, 0.5}}, {:ok, {:decimal, "1", -1000, true, -0.0}},
           {:ok, {:decimal, "0", -1_147_483_646, false, 0.0}},
           {:ok, {:decimal, "1", -1_147_483_646, false, 0.0}}},
      proof: ~LEAN"exact decimal_source_builds_cache_law"
    )

    law(special_decimal_words_preserve_the_sign_and_reject_nonzero_nan_payloads(),
      expects:
        {Decimal.parse("-iNfInItY"), Decimal.parse("+INF"), Decimal.parse("-sNaN000"),
         Decimal.parse("sNaN001"), Decimal.parse("infinite"), Decimal.parse("inf\n")} ===
          {{:ok, {:decimal, :infinity, 0, true, :negative_infinity}},
           {:ok, {:decimal, :infinity, 0, false, :positive_infinity}}, {:ok, {:number, :nan}},
           :error, :error, :error},
      proof: ~LEAN"exact special_decimal_examples"
    )

    law(decimal_grammar_requires_mantissa_digits_and_complete_exponents(),
      expects:
        {Decimal.decimal_source?("+.5E-01"), Decimal.decimal_source?("12.e+2"),
         Decimal.decimal_source?("1e+"), Decimal.decimal_source?(".e2"),
         Decimal.decimal_source?("01\n"), Decimal.decimal_source?("١")} ===
          {true, true, false, false, false, false},
      proof: ~LEAN"exact decimal_syntax_examples"
    )

    law(exponent_drops_leading_zeros_before_saturating(),
      expects:
        {Decimal.parse_exponent("-000000000000000"), Decimal.parse_exponent("+10000000000"),
         Decimal.parse_exponent("-10000000000")} === {0, 1_999_999_998, -1_999_999_998},
      proof: ~LEAN"exact normalization_examples"
    )

    law(coefficient_preserves_significant_digits_and_trailing_zeros(),
      expects: {Decimal.coefficient("0012300"), Decimal.coefficient("0000")} === {"12300", "0"},
      proof: ~LEAN"exact coefficient_examples"
    )

    law(decimal_components_keep_the_sign_scale_and_cache(cache),
      expects:
        {Decimal.new("-001.2300E-01", cache), Decimal.new("+001e02", cache),
         Decimal.new("0.00", cache)} ===
          {{:decimal, "12300", -5, true, cache}, {:decimal, "1", 2, false, cache},
           {:decimal, "0", -2, false, cache}},
      proof: ~LEAN"exact decimal_component_examples cache"
    )

    law(decimal_storage_clamps_exponents_and_rounds_at_the_minimum(),
      expects:
        {Decimal.parsed_decimal({"0", 1_000_000_000, true}),
         Decimal.parsed_decimal({"1", 1_000_000_000, false}),
         Decimal.parsed_decimal({"4", -1_147_483_647, true}),
         Decimal.parsed_decimal({"5", -1_147_483_647, false})} ===
          {{:decimal, "0", 999_999_999, true, -0.0},
           {:decimal, :infinity, 0, false, :positive_infinity},
           {:decimal, "0", -1_147_483_646, true, -0.0},
           {:decimal, "1", -1_147_483_646, false, 0.0}},
      proof: ~LEAN"exact decimal_storage_examples"
    )
  end
end
