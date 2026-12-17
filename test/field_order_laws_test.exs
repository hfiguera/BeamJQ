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
    # These mutually recursive passes change direction as they consume runs.
    # The postlude proves termination and the result on all encoded field keys.
    termination_suffix(&:lists.ukeymerge3_1/11, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:lists.rukeymerge3_1/11, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:lists.ukeymergel/3, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Ordering.field_entries/4, ~LEAN"partial_fixpoint")
    termination_suffix(&Ordering.sorted_values/1, ~LEAN"partial_fixpoint")
    termination_suffix(&OrderRuns.collect/4, ~LEAN"partial_fixpoint")
    termination_suffix(&OrderRuns.run_tail/4, ~LEAN"partial_fixpoint")

    # The postlude proves all three operations for arbitrary lengths. These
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

    law(unique_keeps_first_across_runs(first, second, third),
      ensures:
        (
          a = %{"k" => 3, "v" => first}
          b = %{"k" => 4, "v" => second}
          c = %{"k" => 5, "v" => third}
          d = %{"k" => 1}
          e = %{"k" => 2}
          sel = {:array, {:pipe, :iterate, {:array, {:access, "k"}}}}

          Ordering.project(:unique, [a, b, c, d, e, %{"k" => 3}, %{"k" => 4}, %{"k" => 5}], sel) ===
            {:ok, {:array, [d, e, a, b, c]}}
        ),
      proof: ~LEAN"""
      refine ⟨1, fun depth h => ?_⟩
      simp only [Lynx.apply, «unique_keeps_first_across_runs:ensures/3», Lynx.Except.pure_eq_ok,
        Lynx.Except.ok_bind]
      apply check_output
      cases depth <;> first | omega | cbv
      """
    )

    law(unique_missing_and_null(first, second),
      ensures:
        (
          missing = %{"v" => first}
          explicit = %{"k" => nil, "v" => second}
          flag = %{"k" => false}
          number = %{"k" => 0}
          sel = {:array, {:pipe, :iterate, {:array, {:access, "k"}}}}

          Ordering.project(:unique, {:array, [number, missing, flag, nil, explicit]}, sel) ===
            {:ok, {:array, [missing, flag, number]}}
        ),
      proof: ~LEAN"""
      refine ⟨1, fun depth h => ?_⟩
      simp only [Lynx.apply, «unique_missing_and_null:ensures/2», Lynx.Except.pure_eq_ok,
        Lynx.Except.ok_bind]
      apply check_output
      cases depth <;> first | omega | cbv
      """
    )
  end
end
