defmodule BeamJQ.Verification.C09LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Decimal, Flatten, Number}
  alias BeamJQ.Evaluator.FlattenWorklist

  @compile {:no_warn_undefined, {FlattenWorklist, :descend, 3}}
  laws "flatten leaves objects intact within arrays" do
    termination_suffix(&FlattenWorklist.descend/3, ~LEAN"partial_fixpoint")

    law(nested_objects_remain_leaves(value, depth, callback),
      expects: FlattenWorklist.descend(%{key: value}, depth, callback) === :leaf,
      proof: ~LEAN"""
      refine ⟨0, fun fuel _ => ?_⟩
      simp [Lynx.apply, «nested_objects_remain_leaves:ensures/3», Elixir.BeamJQ.Evaluator.FlattenWorklist.«descend/3».eq_def, Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2»]
      split <;> rfl
      """
    )
  end

  laws "flatten classifies depths against numeric zero" do
    cutoff(&Decimal.rounded_arithmetic_value/3)
    termination_suffix(&Decimal.ordering_key/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.trim_coefficient_zeros/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")

    law(integer_depth_order_uses_the_sign(depth),
      requires: is_integer(depth),
      expects:
        Flatten.depth_order(depth) ===
          cond do
            depth < 0 -> :lt
            depth == 0 -> :eq
            true -> :gt
          end,
      proof: ~LEAN"""
      open Erlang.erlang Elixir.BeamJQ.Number in
      cases depth <;> simp [«integer_depth_order_uses_the_sign:requires/1»,
        «is_integer/1», Lynx.Term.true] at requires
      rename_i value
      have ordered : Elixir.BeamJQ.Flatten.«depth_order/1» (.integer value) =
          «order/2» (.integer value) (.integer 0) := rfl
      unfold «integer_depth_order_uses_the_sign:ensures/1»
      rw [ordered]
      unfold «order/2»
      by_cases negative : value < 0 <;> by_cases zero : value = 0 <;>
        simp [«</2_integers», «==/2», «=:=/2», negative, zero, Lynx.Term.true, Lynx.Term.false] at *
      """
    )

    law(depth_order_uses_the_jq_type_order_for_nonnumbers(item, text),
      requires: is_binary(text),
      expects:
        {Flatten.depth_order(nil), Flatten.depth_order(false), Flatten.depth_order(true),
         Flatten.depth_order(text), Flatten.depth_order([item]),
         Flatten.depth_order({:array, [item]}), Flatten.depth_order(%{key: item})} ===
          {:lt, :lt, :lt, :gt, :gt, :gt, :gt},
      proof: ~LEAN"""
      cases text <;> simp [«depth_order_uses_the_jq_type_order_for_nonnumbers:requires/2»,
        Erlang.erlang.«is_binary/1», Lynx.Term.true] at requires
      rename_i bytes last valid
      have binary : Erlang.erlang.«is_binary/1» (.bitstring bytes last valid) = .ok Lynx.Term.true :=
        requires
      have textOrder : Elixir.BeamJQ.Flatten.«depth_order/1» (.bitstring bytes last valid) =
          .ok (.atom "gt") := by
        unfold Elixir.BeamJQ.Flatten.«depth_order/1»
        simp [Erlang.erlang.«is_number/1», Erlang.erlang.«is_tuple/1»,
          Lynx.Except.andAlso, Lynx.Except.orElse, binary, Lynx.Term.true, Lynx.Term.false]
      unfold «depth_order_uses_the_jq_type_order_for_nonnumbers:ensures/2»
      simp only [textOrder, Lynx.Except.ok_bind]
      rfl
      """
    )
  end
end
