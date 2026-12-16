defmodule BeamJQ.Verification.C08LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Fold

  laws "reduce updates preserve surrounding pending work" do
    termination_suffix(&:lists.keyreplace3/4, ~LEAN"partial_fixpoint")

    law(reduce_updates_its_own_pending_frame(value, old, context, pipeline, rest),
      ensures:
        Fold.accept_update(
          [
            {:other, :irrelevant},
            {:fold, {:fold_finish, old, :reduce, pipeline, context}} | rest
          ],
          :fold,
          value,
          :reduce
        ) ===
          {:advance,
           [
             {:other, :irrelevant},
             {:fold, {:fold_finish, value, :reduce, pipeline, context}} | rest
           ]},
      proof: ~LEAN"""
      simp [«reduce_updates_its_own_pending_frame:ensures/5», Elixir.BeamJQ.Evaluator.Fold.«accept_update/4», Elixir.BeamJQ.Evaluator.Fold.«replace_accumulator/3», Elixir.List.«keyfind/3», Elixir.List.«keyfind/4», Elixir.List.«keyreplace/4», Erlang.lists.«keyfind/3», Erlang.lists.«keyreplace/4», Erlang.lists.«keyreplace3/4».eq_def, Erlang.erlang.«element/2», Erlang.erlang.«and/2», Erlang.erlang.«==/2», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
