defmodule BeamJQ.ArrayUpdateLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.ArrayUpdate

  laws "single-pass array updates" do
    postlude("array_update_laws")
    termination_suffix(&ArrayUpdate.collect/5, ~LEAN"partial_fixpoint")

    law(deletion_preserves_index_and_cursor(first, removed, last, source),
      ensures:
        ArrayUpdate.collect([first, removed, last], 0, source, [], &edit/3) ===
          {:done, {:array, [{0, source}, {2, removed}]}, last},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => three_slots depth first removed last source⟩
      """
    )
  end

  defp edit(item, 1, _cursor), do: {:drop, item}
  defp edit(item, index, cursor), do: {:keep, {index, cursor}, item}
end
