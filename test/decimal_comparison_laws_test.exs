defmodule BeamJQ.DecimalComparisonLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Decimal

  laws "decimal comparison of stored coefficients" do
    postlude("decimal_comparison_laws")
    cutoff(&Decimal.new/2)
    cutoff(&Decimal.from_float/1)
    termination_suffix(&Decimal.ordering_key/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.trim_coefficient_zeros/1, ~LEAN"partial_fixpoint")

    law(normalized_decimal_order_ignores_the_cache(left, right),
      expects:
        {Decimal.compare({:decimal, "1200", -2, false, left}, {:decimal, "12", 0, false, right}),
         Decimal.compare({:decimal, "20", 0, true, left}, {:decimal, "190", -1, true, right}),
         Decimal.compare({:decimal, "99", -1, false, left}, {:decimal, "1", 1, false, right}),
         Decimal.compare({:decimal, "0", -3, true, left}, {:decimal, "0", 10, false, right})} ===
          {:eq, :lt, :lt, :eq},
      proof: ~LEAN"exact normalized_order_law left right"
    )

    law(arithmetic_coefficient_uses_half_even_rounding(),
      expects:
        {Decimal.round_arithmetic_coefficient(24, ?4, "99"),
         Decimal.round_arithmetic_coefficient(24, ?5, "000"),
         Decimal.round_arithmetic_coefficient(25, ?5, "000"),
         Decimal.round_arithmetic_coefficient(24, ?5, "001"),
         Decimal.round_arithmetic_coefficient(24, ?6, "000")} === {24, 24, 26, 25, 25},
      proof: ~LEAN"exact half_even_rounding_law"
    )
  end
end
