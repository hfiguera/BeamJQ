defmodule BeamJQ.DecimalComparisonLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Decimal

  laws "decimal comparison and arithmetic of stored coefficients" do
    postlude("decimal_comparison_laws")
    cutoff(&Decimal.new/2)
    cutoff(&Decimal.from_float/1)
    termination_suffix(&Decimal.ordering_key/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.trim_coefficient_zeros/1, ~LEAN"partial_fixpoint")

    law(normalized_decimal_order_ignores_the_cache(left, right),
      ensures:
        {Decimal.compare({:decimal, "1200", -2, false, left}, {:decimal, "12", 0, false, right}),
         Decimal.compare({:decimal, "20", 0, true, left}, {:decimal, "190", -1, true, right}),
         Decimal.compare({:decimal, "99", -1, false, left}, {:decimal, "1", 1, false, right}),
         Decimal.compare({:decimal, "0", -3, true, left}, {:decimal, "0", 10, false, right})} ===
          {:eq, :lt, :lt, :eq},
      proof: ~LEAN"exact normalized_order_law left right"
    )

    law(arithmetic_coefficient_uses_half_even_rounding(kept),
      requires: is_integer(kept) and kept >= 0,
      ensures:
        {Decimal.round_arithmetic_coefficient(kept, ?4, "99"),
         Decimal.round_arithmetic_coefficient(kept, ?5, "000"),
         Decimal.round_arithmetic_coefficient(kept, ?5, "001"),
         Decimal.round_arithmetic_coefficient(kept, ?6, "000")} ===
          {kept, kept + rem(kept, 2), kept + 1, kept + 1},
      proof: ~LEAN"exact half_even_rounding_law kept requires"
    )

    law(rounded_decimal_overflow_preserves_the_sign(exponent, cache),
      requires: is_integer(exponent) and exponent >= 290,
      ensures:
        {Decimal.arithmetic_value({:decimal, "10000000000000012501", exponent, false, cache}),
         Decimal.arithmetic_value({:decimal, "10000000000000012501", exponent, true, cache})} ===
          {:positive_infinity, :negative_infinity},
      proof: ~LEAN"exact rounded_overflow_law exponent cache requires"
    )

    law(rounded_decimal_underflow_preserves_the_sign(exponent, cache),
      requires: is_integer(exponent) and exponent <= -344,
      ensures:
        {Decimal.arithmetic_value({:decimal, "10000000000000012501", exponent, false, cache}),
         Decimal.arithmetic_value({:decimal, "10000000000000012501", exponent, true, cache})} ===
          {0.0, -0.0},
      proof: ~LEAN"exact rounded_underflow_law exponent cache requires"
    )

    law(rounded_decimal_converts_to_nearest_binary64(cache),
      ensures:
        {Decimal.arithmetic_value({:decimal, "10000000000000012501", -19, false, cache}),
         Decimal.arithmetic_value({:decimal, "10000000000000012501", -19, true, cache})} ===
          {1.0000000000000013, -1.0000000000000013},
      proof: ~LEAN"exact rounded_binary64_law cache"
    )
  end
end
