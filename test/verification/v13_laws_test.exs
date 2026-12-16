defmodule BeamJQ.Verification.V13LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "empty string index patterns yield no matches" do
    cutoff(&BeamJQ.Value.string_indices/4)
    cutoff(&:binary.compile_pattern/1)

    law(empty_pattern_skips_string_scan(subject),
      ensures: BeamJQ.Value.string_indices(subject, "") === {:array, []},
      proof: ~LEAN"""
      simp [«empty_pattern_skips_string_scan:ensures/1», Elixir.BeamJQ.Value.«string_indices/2», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
