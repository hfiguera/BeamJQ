defmodule BeamJQ.Verification.C06LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Core

  laws "limit count entry decisions" do
    law(limit_dispatches_by_count_order(),
      expects:
        {Core.limit_action(:gt), Core.limit_action(:eq), Core.limit_action(:lt)} ===
          {:start_generator, :advance, {:error, "limit doesn't support negative count"}},
      proof: ~LEAN"""
      simp [«limit_dispatches_by_count_order:ensures/0», Elixir.BeamJQ.Evaluator.Core.«limit_action/1», Erlang.erlang.«=:=/2»]
      exact Lynx.Term.compareExact_self _
      """
    )
  end
end
