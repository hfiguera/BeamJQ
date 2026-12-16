defmodule BeamJQ.MatchingLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Matching

  laws "array windows and structural containment" do
    postlude("matching_laws")
    termination_suffix(&Matching.indices/5, ~LEAN"partial_fixpoint")
    termination_suffix(&Matching.window/4, ~LEAN"partial_fixpoint")
    termination_suffix(&Matching.contains_items/4, ~LEAN"partial_fixpoint")
    termination_suffix(&Matching.contains_item/4, ~LEAN"partial_fixpoint")
    termination_suffix(&Matching.contains_fields/4, ~LEAN"partial_fixpoint")

    law(search_and_inside_lowering(pattern, container, slot),
      ensures:
        BeamJQ.Resolver.index_filter(pattern, :first) ===
          {:pipe, {:indices, pattern}, {:access, 0}} and
          BeamJQ.Resolver.index_filter(pattern, :last) ===
            {:pipe, {:indices, pattern}, {:pipe, {:slice, -1, nil}, {:access, 0}}} and
          BeamJQ.Resolver.inside_filter(container, slot) ===
            {:bind, slot, :identity, {:pipe, container, {:contains, {:variable, slot}}}},
      proof: ~LEAN"exact search_and_inside_law _ _ _"
    )

    law(finds_overlapping_windows(value),
      ensures:
        Matching.indices([value, value, value], [value, value], 0, [], &equal/2) ===
          {:ok, {:array, [0, 1]}},
      proof: ~LEAN"exact ⟨0, fun depth _ => overlaps_law depth value⟩"
    )

    law(array_contains_may_reuse_a_match(value),
      ensures: Matching.contains_items([value], [value, value], 0, &equal_at_depth/3) === true,
      proof: ~LEAN"exact ⟨0, fun depth _ => reuses_member_law depth value⟩"
    )

    law(object_containment_checks_missing_fields(value),
      ensures:
        Matching.contains_fields(%{}, [{:key, value}], 0, &equal_at_depth/3) ===
          (:missing === value),
      proof: ~LEAN"exact ⟨0, fun depth _ => missing_field_law depth value⟩"
    )
  end

  defp equal(left, right), do: left === right
  defp equal_at_depth(left, right, _depth), do: left === right
end
