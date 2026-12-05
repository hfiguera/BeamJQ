defmodule BeamJQ.Verification.C06LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "limit count entry decisions" do
    law(verified_c06(),
      expects:
        {BeamJQ.Evaluator.Core.limit_action(:gt), BeamJQ.Evaluator.Core.limit_action(:eq),
         BeamJQ.Evaluator.Core.limit_action(:lt)} ===
          {:start_generator, :advance, {:error, "limit doesn't support negative count"}},
      proof: ~LEAN"""
      simp [«verified_c06:ensures/0», Elixir.BeamJQ.Evaluator.Core.«limit_action/1», Erlang.erlang.«=:=/2»]
      exact Lynx.Term.compareExact_self _
      """
    )
  end
end
