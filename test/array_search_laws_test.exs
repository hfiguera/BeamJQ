defmodule BeamJQ.ArraySearchLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Comparison, Decimal, Number, Ordering, RuntimeError}
  alias BeamJQ.Evaluator.ArraySearch

  laws "binary search of sorted arrays" do
    postlude("array_search_laws")
    termination_suffix(&ArraySearch.seek/5, ~LEAN"partial_fixpoint")

    law(search_finds_the_only_value(value),
      ensures: ArraySearch.search({value}, value, &equal/2) === {:ok, {:number, 0}},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => finds_single_value_law depth value⟩
      """
    )
  end

  laws "binary search through list conversion" do
    postlude("list_search_laws")
    cutoff(&RuntimeError.invalid_type/2)
    cutoff(&RuntimeError.comparison_too_deep/0)
    cutoff(&Comparison.compare_objects/4)
    cutoff(&Decimal.compare/2)
    cutoff(&Decimal.rounded_arithmetic_value/3)
    cutoff(&:erts_debug.same/2)
    termination_suffix(&Comparison.compare/4, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")
    termination_suffix(&ArraySearch.seek/5, ~LEAN"partial_fixpoint")

    law(empty_list_inserts_at_zero(target),
      ensures: Ordering.search([], target) === {:ok, {:number, -1}},
      proof: ~LEAN"exact ⟨0, fun depth _ => by cbv⟩"
    )

    law(search_finds_sorted_boolean(target),
      requires: is_boolean(target),
      ensures:
        Ordering.search([false, true], target) ===
          {:ok, {:number, if(target, do: 1, else: 0)}},
      proof: ~LEAN"""
      rcases boolean_target target requires with rfl | rfl <;>
        exact ⟨1, fun depth h => by cases depth <;> first | omega | cbv⟩
      """
    )

    law(boolean_follows_null_in_tagged_array(target),
      requires: is_boolean(target),
      ensures: Ordering.search({:array, [nil]}, target) === {:ok, {:number, -2}},
      proof: ~LEAN"""
      rcases boolean_target target requires with rfl | rfl <;>
        exact ⟨1, fun depth h => by cases depth <;> first | omega | cbv⟩
      """
    )
  end

  defp equal(_left, _right), do: :eq
end
