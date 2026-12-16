defmodule BeamJQ.FlattenLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.FlattenWorklist

  laws "flatten array traversal" do
    postlude("flatten_laws")
    termination_suffix(&FlattenWorklist.collect/3, ~LEAN"partial_fixpoint")
    termination_suffix(&FlattenWorklist.descend/3, ~LEAN"partial_fixpoint")

    law(unbounded_visits_nested_values_in_order(number),
      requires: is_integer(number),
      ensures:
        FlattenWorklist.run([{:array, [[], {:array, [number, true]}]}, nil], :unbounded, &stop/1) ===
          {:ok, {:array, [number, true, nil]}},
      proof: ~LEAN"exact ⟨0, fun depth _ => unbounded_order_law depth number requires⟩"
    )

    law(depth_stop_keeps_the_nested_array(value),
      ensures:
        FlattenWorklist.run([{:array, [value]}], 0, &stop/1) ===
          {:ok, {:array, [{:array, [value]}]}},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => depth_stop_law depth value⟩
      """
    )

    law(unbounded_preserves_leaf_payloads_in_mixed_arrays(number, fields),
      requires: is_map(fields),
      ensures:
        FlattenWorklist.run([{:array, [[], fields]}, [[{:number, number}]]], :unbounded, &stop/1) ===
          {:ok, {:array, [fields, {:number, number}]}},
      proof: ~LEAN"""
      exact ⟨0, fun fuel _ => unbounded_forest_law fuel number fields requires⟩
      """
    )
  end

  defp stop(_depth), do: :leaf
end
