defmodule BeamJQ.DecimalInputLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Decimal

  @compile {:no_warn_undefined, {Decimal, :parse_exponent, 1}}
  @compile {:no_warn_undefined, {Decimal, :coefficient, 1}}

  laws "decimal source normalization" do
    postlude("decimal_input_laws")
    termination_suffix(&Decimal.drop_leading_zeros/1, ~LEAN"partial_fixpoint")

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
  end
end
