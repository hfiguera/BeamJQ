defmodule BeamJQ.Verification.N10LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @compile {:no_warn_undefined, {BeamJQ.Evaluator.Assignment, :finish_update, 5}}
  laws "assignment exhaustion keeps the original target and deletion queue" do
    law(verified_n10(source, root, path, deleted),
      expects:
        BeamJQ.Evaluator.Assignment.finish_update(
          {:halt, %{source: source}},
          root,
          path,
          deleted,
          :unused
        ) === {{:ok, root, [path | deleted]}, source},
      proof: ~LEAN"""
      simp [«verified_n10:ensures/4», Elixir.BeamJQ.Evaluator.Assignment.«finish_update/5», Lynx.Term.getMapKeys, Erlang.erlang.«=:=/2»]
      """
    )
  end
end
