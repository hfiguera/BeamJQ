defmodule BeamJQ.Verification.V02LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "numeric length preserves an exact positive decimal" do
    cutoff(&BeamJQ.Value.codepoints/2)
    cutoff(&BeamJQ.RuntimeError.invalid_length/1)
    termination_suffix(&BeamJQ.Value.length/1, ~LEAN"partial_fixpoint")

    law(length_preserves_positive_decimal_storage(digits, scale, cached),
      expects:
        BeamJQ.Value.length({:decimal, digits, scale, false, cached}) ===
          {:ok, {:decimal, digits, scale, false, cached}},
      proof: ~LEAN"""
      simp [«length_preserves_positive_decimal_storage:ensures/3», Elixir.BeamJQ.Value.«length/1».eq_def, Elixir.BeamJQ.Number.«absolute/1», Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«is_tuple/1», Erlang.erlang.«is_number/1», Erlang.erlang.«is_list/1», Lynx.Except.andAlso, Lynx.Except.orElse, Erlang.erlang.«==/2», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
