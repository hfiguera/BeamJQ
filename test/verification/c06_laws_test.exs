defmodule BeamJQ.Verification.C06LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Core

  laws "limit count entry decisions" do
    law(limit_dispatches_by_count_order(order),
      requires: order in [:gt, :eq, :lt],
      ensures:
        Core.limit_action(order) ===
          case order do
            :gt -> :start_generator
            :eq -> :advance
            :lt -> {:error, "limit doesn't support negative count"}
          end,
      proof: ~LEAN"""
      have choices : order = .atom "gt" ∨ order = .atom "eq" ∨ order = .atom "lt" := by
        simp [«limit_dispatches_by_count_order:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl | rfl <;> cbv
      """
    )
  end
end
