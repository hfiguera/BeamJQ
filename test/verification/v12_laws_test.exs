defmodule BeamJQ.Verification.V12LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "empty extrema require no key comparison" do
    cutoff(&BeamJQ.Evaluator.Extrema.scan/5)

    law(verified_v12(compare),
      expects:
        {BeamJQ.Evaluator.Extrema.select(:min, [], [], compare),
         BeamJQ.Evaluator.Extrema.select(:max, [], [], compare)} === {{:ok, nil}, {:ok, nil}},
      proof: ~LEAN"""
      simp [«verified_v12:ensures/1», Elixir.BeamJQ.Evaluator.Extrema.«select/4», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
