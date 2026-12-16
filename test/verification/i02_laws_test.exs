defmodule BeamJQ.Verification.I02LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "built-in registry distinguishes selected arities",
    options: [maxRecDepth: 12_000, maxHeartbeats: 3_000_000] do
    law(source_registry_accepts_only_registered_arities_up_to_five(arity),
      requires: arity in [0, 1, 2, 3, 4, 5],
      ensures:
        {BeamJQ.Builtins.fetch({"INDEX", arity}) != :error,
         BeamJQ.Builtins.fetch({"JOIN", arity}) != :error,
         BeamJQ.Builtins.fetch({"IN", arity}) != :error,
         BeamJQ.Builtins.fetch({"truncate_stream", arity}) != :error} ===
          {arity in [1, 2], arity in [2, 3, 4], arity in [1, 2], arity == 1},
      proof: ~LEAN"""
      have choices : arity = .integer 0 ∨ arity = .integer 1 ∨ arity = .integer 2 ∨ arity = .integer 3 ∨ arity = .integer 4 ∨ arity = .integer 5 := by
        simp [«source_registry_accepts_only_registered_arities_up_to_five:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;> cbv
      """
    )
  end
end
