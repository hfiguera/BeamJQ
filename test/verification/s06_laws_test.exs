defmodule BeamJQ.Verification.S06LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "join forwards array-valued elements to addition" do
    cutoff(&BeamJQ.JSON.encode/1)

    law(join_preserves_both_array_representations(value),
      expects:
        {BeamJQ.Value.join_value([value]), BeamJQ.Value.join_value({:array, [value]})} ===
          {[value], {:array, [value]}},
      proof: ~LEAN"""
      simp [«join_preserves_both_array_representations:ensures/1», Elixir.BeamJQ.Value.«join_value/1», Erlang.erlang.«is_number/1», Erlang.erlang.«is_boolean/1», Erlang.erlang.«is_tuple/1», Erlang.erlang.«element/2», Erlang.erlang.«tuple_size/1», Erlang.erlang.«==/2», Lynx.Except.andAlso, Lynx.Except.orElse, Erlang.erlang.«=:=/2»]
      """
    )
  end
end
