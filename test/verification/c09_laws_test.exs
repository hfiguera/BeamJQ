defmodule BeamJQ.Verification.C09LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.FlattenWorklist

  @compile {:no_warn_undefined, {FlattenWorklist, :descend, 3}}
  laws "flatten leaves objects intact within arrays" do
    termination_suffix(&FlattenWorklist.descend/3, ~LEAN"partial_fixpoint")

    law(nested_objects_remain_leaves(value, depth, callback),
      expects: FlattenWorklist.descend(%{key: value}, depth, callback) === :leaf,
      proof: ~LEAN"""
      refine ⟨0, fun fuel _ => ?_⟩
      simp [Lynx.apply, «nested_objects_remain_leaves:ensures/3», Elixir.BeamJQ.Evaluator.FlattenWorklist.«descend/3».eq_def, Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2»]
      split <;> rfl
      """
    )
  end
end
