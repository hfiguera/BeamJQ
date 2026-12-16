defmodule BeamJQ.FieldOrderLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.OrderRuns
  alias BeamJQ.Ordering

  laws "stable scalar field sorting and grouping",
    options: [maxRecDepth: 8192, maxHeartbeats: 1_500_000] do
    postlude("field_order_laws")
    cutoff(&Ordering.extremum/3)
    cutoff(&Ordering.order_by/3)
    cutoff(&Ordering.sort_entries/2)
    cutoff(&Ordering.field_keys/3)
    cutoff(&BeamJQ.Path.access/2)
    cutoff(&Enumerable.reduce/3)
    cutoff(&:lists.ukeysort/2)
    termination_suffix(&Ordering.field_entries/4, ~LEAN"partial_fixpoint")
    termination_suffix(&Ordering.sorted_values/1, ~LEAN"partial_fixpoint")
    termination_suffix(&OrderRuns.collect/4, ~LEAN"partial_fixpoint")
    termination_suffix(&OrderRuns.run_tail/4, ~LEAN"partial_fixpoint")

    # The postlude proves arbitrary-length sorting and grouping. These
    # laws pin the selector and output shapes with arbitrary row payloads.
    law(stable_sort(first, second, third),
      ensures:
        (
          a = %{"k" => 2, "v" => first}
          b = %{"k" => 1, "v" => second}
          c = %{"k" => 2, "v" => third}
          sel = {:array, {:pipe, :iterate, {:array, {:access, "k"}}}}
          Ordering.project(:sort, [a, b, c], sel) === {:ok, {:array, [b, a, c]}}
        ),
      proof: ~LEAN"""
      refine ⟨1, fun depth h => ?_⟩
      simp only [Lynx.apply, «stable_sort:ensures/3», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
      apply check_output
      cases depth <;> first | omega | cbv
      """
    )

    law(stable_group(first, second, third),
      ensures:
        (
          a = %{"k" => 2, "v" => first}
          b = %{"k" => 1, "v" => second}
          c = %{"k" => 2, "v" => third}
          sel = {:array, {:pipe, :iterate, {:array, {:access, "k"}}}}

          Ordering.project(:group, [a, b, c], sel) ===
            {:ok, {:array, [{:array, [b]}, {:array, [a, c]}]}}
        ),
      proof: ~LEAN"""
      refine ⟨1, fun depth h => ?_⟩
      simp only [Lynx.apply, «stable_group:ensures/3», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
      apply check_output
      cases depth <;> first | omega | cbv
      """
    )

    law(missing_field_groups_with_null(value),
      ensures:
        (
          missing = %{"v" => value}
          flag = %{"k" => false}
          number = %{"k" => 0}
          sel = {:array, {:pipe, :iterate, {:array, {:access, "k"}}}}

          Ordering.project(:group, {:array, [number, missing, flag, nil]}, sel) ===
            {:ok, {:array, [{:array, [missing, nil]}, {:array, [flag]}, {:array, [number]}]}}
        ),
      proof: ~LEAN"""
      refine ⟨1, fun depth h => ?_⟩
      simp only [Lynx.apply, «missing_field_groups_with_null:ensures/1», Lynx.Except.pure_eq_ok,
        Lynx.Except.ok_bind]
      apply check_output
      cases depth <;> first | omega | cbv
      """
    )
  end
end
