defmodule BeamJQ.FlattenLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.FlattenWorklist

  laws "flatten array traversal" do
    postlude("flatten_laws")
    termination_suffix(&FlattenWorklist.collect/3, ~LEAN"partial_fixpoint")
    termination_suffix(&FlattenWorklist.descend/3, ~LEAN"partial_fixpoint")

    law(unbounded_visits_nested_values_in_order(),
      expects:
        FlattenWorklist.run([{:array, [[], {:array, [1, true]}]}, nil], :unbounded, &stop/1) ===
          {:ok, {:array, [1, true, nil]}},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => unbounded_order_law depth⟩
      """
    )

    law(depth_stop_keeps_the_nested_array(value),
      expects:
        FlattenWorklist.run([{:array, [value]}], 0, &stop/1) ===
          {:ok, {:array, [{:array, [value]}]}},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => depth_stop_law depth value⟩
      """
    )
  end

  defp stop(_depth), do: :leaf
end
