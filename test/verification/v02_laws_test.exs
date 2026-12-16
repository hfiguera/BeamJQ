defmodule BeamJQ.Verification.V02LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{RuntimeError, Value}

  laws "numeric length preserves an exact positive decimal" do
    cutoff(&BeamJQ.Value.codepoints/2)
    cutoff(&BeamJQ.RuntimeError.invalid_length/1)
    termination_suffix(&BeamJQ.Value.length/1, ~LEAN"partial_fixpoint")

    law(length_preserves_positive_decimal_storage(digits, scale, cached),
      ensures:
        BeamJQ.Value.length({:decimal, digits, scale, false, cached}) ===
          {:ok, {:decimal, digits, scale, false, cached}},
      proof: ~LEAN"""
      simp [«length_preserves_positive_decimal_storage:ensures/3», Elixir.BeamJQ.Value.«length/1».eq_def, Elixir.BeamJQ.Number.«absolute/1», Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«is_tuple/1», Erlang.erlang.«is_number/1», Erlang.erlang.«is_list/1», Lynx.Except.andAlso, Lynx.Except.orElse, Erlang.erlang.«==/2», Erlang.erlang.«=:=/2»]
      """
    )
  end

  laws "length of booleans and exact decimal magnitudes" do
    cutoff(&Value.codepoints/2)
    cutoff(&RuntimeError.describe/1)
    termination_suffix(&Value.length/1, ~LEAN"partial_fixpoint")

    law(length_rejects_both_boolean_values_with_their_jq_diagnostic(value),
      requires: is_boolean(value),
      ensures:
        Value.length(value) ===
          {:error,
           %RuntimeError{
             message:
               if(value,
                 do: "boolean (true) has no length",
                 else: "boolean (false) has no length"
               )
           }},
      proof: ~LEAN"""
      have choices : value = Lynx.Term.true ∨ value = Lynx.Term.false := by
        unfold «length_rejects_both_boolean_values_with_their_jq_diagnostic:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl <;> (set_option maxRecDepth 4096 in cbv)
      """
    )

    law(length_preserves_the_coefficient_when_negating_a_decimal_infinity(digits, scale),
      requires: is_binary(digits),
      ensures:
        Value.length({:decimal, digits, scale, true, :negative_infinity}) ===
          {:ok, {:decimal, digits, scale, false, :positive_infinity}},
      proof: ~LEAN"""
      change Erlang.erlang.«is_binary/1» digits = .ok Lynx.Term.true at requires
      cases digits <;> simp [Erlang.erlang.«is_binary/1», Lynx.Term.true, Lynx.Term.false] at requires
      simp [«length_preserves_the_coefficient_when_negating_a_decimal_infinity:ensures/2»,
        Elixir.BeamJQ.Value.«length/1».eq_def, Elixir.BeamJQ.Number.«absolute/1»,
        Elixir.BeamJQ.Decimal.«negate/1», Elixir.BeamJQ.Decimal.«infinity_value/1»,
        Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«is_tuple/1»,
        Erlang.erlang.«is_number/1», Erlang.erlang.«is_list/1», Erlang.erlang.«==/2»,
        Erlang.erlang.«=:=/2», Erlang.erlang.«not/1», Lynx.Except.andAlso, Lynx.Except.orElse]
      """
    )

    law(length_preserves_the_literal_infinity_category(scale),
      ensures:
        Value.length({:decimal, :infinity, scale, true, :negative_infinity}) ===
          {:ok, {:decimal, :infinity, 0, false, :positive_infinity}},
      proof: ~LEAN"cbv"
    )
  end
end
