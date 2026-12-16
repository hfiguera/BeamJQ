defmodule BeamJQ.Verification.C05LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Core

  laws "stepped range direction dispatch" do
    law(step_direction_selects_the_range_stop_order(step),
      ensures:
        {Core.range_mode(:gt, step), Core.range_mode(:lt, step), Core.range_mode(:eq, step)} ===
          {{:lt, step}, {:gt, step}, :advance},
      proof: ~LEAN"""
      simp [«step_direction_selects_the_range_stop_order:ensures/1», Elixir.BeamJQ.Evaluator.Core.«range_mode/2», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
