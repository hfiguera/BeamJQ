defmodule BeamJQ.NumericPredicateLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Decimal, Number, Numeric}

  laws "binary64 numeric predicates" do
    postlude("numeric_predicate_laws")
    cutoff(&Decimal.rounded_arithmetic_value/3)
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")

    law(finite_classification_matches_binary64_fields(value),
      requires: is_float(value),
      ensures:
        Numeric.predicate(:normal, {:number, value}) === nonzero_exponent?(value) and
          Numeric.predicate(:infinite, {:number, value}) === false and
          Numeric.predicate(:nan, {:number, value}) === false,
      proof: ~LEAN"exact finite_classification_law _ requires"
    )

    law(special_classifications_are_disjoint(special),
      requires: special in [:nan, :negative_infinity, :positive_infinity],
      ensures: classifications({:number, special}) === [false, special != :nan, special == :nan],
      proof: ~LEAN"""
      apply special_classifications_law
      simp [«special_classifications_are_disjoint:requires/1», Lynx.Term.true] at requires
      grind
      """
    )
  end

  defp nonzero_exponent?(value) do
    <<_sign::1, exponent::11, _fraction::52>> = <<value::float>>
    exponent != 0
  end

  defp classifications(value) do
    [
      Numeric.predicate(:normal, value),
      Numeric.predicate(:infinite, value),
      Numeric.predicate(:nan, value)
    ]
  end
end
