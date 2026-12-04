defmodule BeamJQ.IEEEPathOrderLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Comparison, Decimal, Number, PathOrder}

  laws "IEEE fallback path sorting" do
    postlude("ieee_path_order_laws")

    # The concrete comparisons end at the IEEE keys. The preservation proof works for any comparator.
    cutoff(&Comparison.compare_objects/4)
    cutoff(&Decimal.compare/2)
    cutoff(&Decimal.rounded_arithmetic_value/3)
    cutoff(&:erts_debug.same/2)

    termination_suffix(&PathOrder.ordered_values?/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&PathOrder.singletons/1, ~LEAN"partial_fixpoint")
    termination_suffix(&PathOrder.merge_runs/1, ~LEAN"partial_fixpoint")
    termination_suffix(&PathOrder.merge_pairs/1, ~LEAN"partial_fixpoint")
    termination_suffix(&PathOrder.merge/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Comparison.compare/4, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")
    termination_suffix(&:lists.fsplit_1/6, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:lists.fsplit_2/6, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:lists.fmergel/4, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:lists.fmerge2_1/5, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:lists.rfmerge2_1/5, ~LEAN"partial_fixpoint", recur: true)

    law(orders_ieee_paths(first_nan_tail, second_nan_tail),
      expects:
        PathOrder.sort([
          [{:number, :positive_infinity}],
          [{:number, :nan}, first_nan_tail],
          [{:number, 1.5}],
          [{:number, :nan}, second_nan_tail],
          [{:number, :negative_infinity}],
          [{:number, -0.5}]
        ]) === [
          [{:number, :nan}, first_nan_tail],
          [{:number, :nan}, second_nan_tail],
          [{:number, :negative_infinity}],
          [{:number, -0.5}],
          [{:number, 1.5}],
          [{:number, :positive_infinity}]
        ],
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => orders_ieee_paths depth _ _⟩
      """
    )
  end
end
