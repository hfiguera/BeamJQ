defmodule BeamJQ.Verification.C09LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Decimal, Flatten, JSON, Number, Object, RuntimeError}

  alias BeamJQ.Evaluator.{Core, ErrorHandler, FlattenWorklist}

  laws "flatten negative depth errors" do
    cutoff(&JSON.encode/1)

    law(binary_errors_preserve_the_public_catch_payload(message),
      requires: is_binary(message),
      ensures:
        (
          error = RuntimeError.from_value(message)

          error === %RuntimeError{message: message, payload: {:value, message}} and
            RuntimeError.catch_value(error) === message
        ),
      proof: ~LEAN"""
      cases message <;> simp [«binary_errors_preserve_the_public_catch_payload:requires/1», Erlang.erlang.«is_binary/1», Lynx.Term.true, Lynx.Term.false] at requires
      rename_i bytes bits valid
      by_cases aligned : bits = 0
      case neg => simp [aligned] at requires
      subst bits
      simp [«binary_errors_preserve_the_public_catch_payload:ensures/1», Elixir.BeamJQ.RuntimeError.«from_value/1», Elixir.BeamJQ.RuntimeError.«catch_value/1»,
        Erlang.erlang.«=:=/2», Lynx.Term.getMapKeys]
      """
    )

    law(binary_errors_without_a_handler_are_uncaught(message, pending),
      requires: is_binary(message),
      ensures: ErrorHandler.route(RuntimeError.from_value(message), [], pending) === :uncaught,
      proof: ~LEAN"""
      cases message <;> simp [«binary_errors_without_a_handler_are_uncaught:requires/2», Erlang.erlang.«is_binary/1», Lynx.Term.true, Lynx.Term.false] at requires
      rename_i bytes bits valid
      by_cases aligned : bits = 0
      case neg => simp [aligned] at requires
      subst bits
      rfl
      """
    )
  end

  laws "flatten leaves objects intact within arrays" do
    termination_suffix(&FlattenWorklist.descend/3, ~LEAN"partial_fixpoint")

    law(nested_objects_remain_leaves(value, depth, callback),
      ensures: FlattenWorklist.descend(%{key: value}, depth, callback) === :leaf,
      proof: ~LEAN"""
      refine ⟨0, fun fuel _ => ?_⟩
      simp [Lynx.apply, «nested_objects_remain_leaves:ensures/3», Elixir.BeamJQ.Evaluator.FlattenWorklist.«descend/3».eq_def, Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2»]
      split <;> rfl
      """
    )
  end

  laws "flatten classifies depths against numeric zero" do
    postlude("../flatten_validation_laws")
    cutoff(&Decimal.rounded_arithmetic_value/3)
    termination_suffix(&Decimal.ordering_key/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.trim_coefficient_zeros/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")

    law(flatten_selects_its_branch_from_depth_order(depth),
      requires: is_atom(Flatten.depth_order(depth)),
      ensures:
        Core.flatten_depth_action(depth) ===
          case Flatten.depth_order(depth) do
            :lt -> {:error, "flatten depth must not be negative"}
            _order -> :run
          end,
      proof: ~LEAN"exact flatten_selects_its_branch_from_depth_order_law depth requires"
    )

    law(integer_depth_order_uses_the_sign(depth),
      requires: is_integer(depth),
      ensures:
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
      ensures:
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

  laws "flatten preserves object insertion order" do
    postlude("../flatten_object_laws")

    # Object entries and their values use the list clause of Enum.map/2.
    cutoff(&Enumerable.reduce/3)
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff(&RuntimeError.invalid_iteration/1)
    cutoff(&RuntimeError.invalid_arithmetic/3)
    cutoff(&Decimal.compare/2)
    cutoff(&Decimal.rounded_arithmetic_value/3)
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Flatten.run/2, ~LEAN"partial_fixpoint")
    termination_suffix(&FlattenWorklist.collect/3, ~LEAN"partial_fixpoint")
    termination_suffix(&FlattenWorklist.descend/3, ~LEAN"partial_fixpoint")

    law(flatten_visits_object_values_in_insertion_order(first, last),
      ensures:
        Flatten.run(
          %Object{
            fields: %{"a" => [], "b" => {:array, [[{:number, last}]]}, "z" => [{:number, first}]},
            reverse_keys: ["b", "a", "z"]
          },
          :unbounded
        ) === {:ok, {:array, [{:number, first}, {:number, last}]}},
      proof: ~LEAN"exact ⟨0, fun fuel _ => object_insertion_order_law fuel first last⟩"
    )
  end
end
