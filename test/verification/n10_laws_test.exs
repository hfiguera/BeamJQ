defmodule BeamJQ.Verification.N10LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Assignment

  @compile {:no_warn_undefined, {Assignment, :finish_update, 5}}
  laws "assignment exhaustion keeps the original target and deletion queue" do
    law(exhausted_updates_preserve_root_and_queue_target(source, root, path, deleted),
      expects:
        Assignment.finish_update(
          {:halt, %{source: source}},
          root,
          path,
          deleted,
          :unused
        ) === {{:ok, root, [path | deleted]}, source},
      proof: ~LEAN"""
      simp [«exhausted_updates_preserve_root_and_queue_target:ensures/4», Elixir.BeamJQ.Evaluator.Assignment.«finish_update/5», Lynx.Term.getMapKeys, Erlang.erlang.«=:=/2»]
      """
    )
  end
end
