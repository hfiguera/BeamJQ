defmodule BeamJQ.DirectOrderLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Ordering, RuntimeError}

  laws "direct sort and unique" do
    postlude("direct_order_laws")
    cutoff(&Ordering.extremum/3)
    cutoff(&Ordering.sort_entries/2)
    cutoff(&Enum.map/2)
    cutoff(&RuntimeError.invalid_order/1)
    cutoff(&RuntimeError.invalid_extremum/2)

    law(direct_sort_and_unique(xs),
      requires: :lists.all(&Ordering.direct_key?/1, xs),
      ensures:
        {Ordering.order(:sort, xs), Ordering.order(:unique, {:array, xs})} ===
          {{:ok, {:array, :lists.sort(xs)}}, {:ok, {:array, :lists.usort(xs)}}},
      proof: ~LEAN"""
      obtain ⟨bound, valid⟩ := requires
      exact ⟨bound, fun depth h => direct_law depth xs (valid depth h)⟩
      """
    )
  end
end
