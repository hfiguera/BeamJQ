defmodule BeamJQ.Verification.C05LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "stepped range direction dispatch" do
    law(verified_c05(step),
      expects:
        {BeamJQ.Evaluator.Core.range_mode(:gt, step), BeamJQ.Evaluator.Core.range_mode(:lt, step),
         BeamJQ.Evaluator.Core.range_mode(:eq, step)} === {{:lt, step}, {:gt, step}, :advance},
      proof: ~LEAN"""
      simp [«verified_c05:ensures/1», Elixir.BeamJQ.Evaluator.Core.«range_mode/2», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
