defmodule BeamJQ.DecimalSelectorLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Decimal, Number, Path}
  alias BeamJQ.Evaluator.Navigation

  laws "short decimal array selectors" do
    postlude("decimal_selector_laws")
    cutoff(&Decimal.rounded_arithmetic_value/3)
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Navigation.ordered_location/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Navigation.separate_locations?/2, ~LEAN"partial_fixpoint")

    law(index_uses_cached_float(digits, exponent, negative, cached),
      requires: is_binary(digits) and byte_size(digits) <= 17 and is_float(cached),
      ensures:
        Path.index({:decimal, digits, exponent, negative, cached}) ===
          min(max(trunc(cached), -2_147_483_648), 2_147_483_647),
      proof: ~LEAN"exact index_uses_cached_float_law _ _ _ _ requires"
    )

    law(fractional_aliases_preserve_provenance(id, items),
      ensures:
        Navigation.binding_changes_path?(
          {[{:decimal, "8", -1, false, 0.8}, "row"], {:array, items}, {:normal, id}},
          {:array, items},
          {id, [{:decimal, "3", -1, false, 0.3}, "row"]}
        ) === false,
      proof: ~LEAN"exact fractional_aliases_preserve_provenance_law _ _"
    )
  end
end
