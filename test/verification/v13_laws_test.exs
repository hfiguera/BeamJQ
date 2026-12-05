defmodule BeamJQ.Verification.V13LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "empty string index patterns yield no matches" do
    cutoff(&BeamJQ.Value.string_indices/4)
    cutoff(&:binary.compile_pattern/1)

    law(verified_v13(subject),
      expects: BeamJQ.Value.string_indices(subject, "") === {:array, []},
      proof: ~LEAN"""
      simp [«verified_v13:ensures/1», Elixir.BeamJQ.Value.«string_indices/2», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
