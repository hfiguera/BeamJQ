defmodule BeamJQ.Verification.V12LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Extrema

  laws "empty extrema require no key comparison" do
    cutoff(&Extrema.scan/5)

    law(empty_extrema_return_null_without_comparing(compare),
      ensures:
        {Extrema.select(:min, [], [], compare), Extrema.select(:max, [], [], compare)} ===
          {{:ok, nil}, {:ok, nil}},
      proof: ~LEAN"""
      simp [«empty_extrema_return_null_without_comparing:ensures/1», Elixir.BeamJQ.Evaluator.Extrema.«select/4», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
