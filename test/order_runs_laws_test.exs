defmodule BeamJQ.OrderRunsLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.OrderRuns

  laws "sorted runs and first representatives" do
    postlude("order_runs_laws")
    termination_suffix(&OrderRuns.run_tail/4, ~LEAN"partial_fixpoint")
    termination_suffix(&OrderRuns.collect/4, ~LEAN"partial_fixpoint")

    law(group_and_unique_keep_stable_order(first, second, third),
      ensures:
        OrderRuns.collect(:group, [{:a, first}, {:a, second}, {:b, third}], &equal/2) ===
          [{:array, [first, second]}, {:array, [third]}] and
          OrderRuns.collect(:unique, [{:a, first}, {:a, second}, {:b, third}], &equal/2) === [
            first,
            third
          ],
      proof: ~LEAN"exact ⟨0, fun depth _ => group_and_unique_law depth first second third⟩"
    )
  end

  defp equal(left, right), do: left === right
end
