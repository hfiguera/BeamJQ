defmodule BeamJQ.Verification.C09LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @compile {:no_warn_undefined, {BeamJQ.Evaluator.FlattenWorklist, :descend, 3}}
  laws "flatten leaves objects intact within arrays" do
    termination_suffix(&BeamJQ.Evaluator.FlattenWorklist.descend/3, ~LEAN"partial_fixpoint")

    law(verified_c09(value, depth, callback),
      expects: BeamJQ.Evaluator.FlattenWorklist.descend(%{key: value}, depth, callback) === :leaf,
      proof: ~LEAN"""
      refine ⟨0, fun fuel _ => ?_⟩
      simp [Lynx.apply, «verified_c09:ensures/3», Elixir.BeamJQ.Evaluator.FlattenWorklist.«descend/3».eq_def, Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2»]
      split <;> rfl
      """
    )
  end
end
