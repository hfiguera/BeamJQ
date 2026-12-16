defmodule BeamJQ.ArithmeticLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Comparison, Decimal, Flatten, Number, Object, Operators, RuntimeError, Value}
  alias BeamJQ.Evaluator.{Core, FlattenWorklist, Limit, Search}

  laws "string repetition" do
    postlude("repetition_laws")

    law(zero_repetitions_are_empty(string),
      requires: is_binary(string),
      ensures: Operators.copy_string(string, 0) === {:ok, ""},
      proof: ~LEAN"exact zero_copies string requires"
    )
  end

  laws "binary64 arithmetic edge cases" do
    postlude("arithmetic_laws")

    # Ordered flatten maps a proper entry list before using numeric subtraction.
    cutoff(&Comparison.compare_objects/4)
    cutoff(&Decimal.from_float/1)
    cutoff(&:erts_debug.same/2)
    cutoff(&RuntimeError.invalid_iteration/1)
    cutoff(&RuntimeError.invalid_arithmetic/3)
    cutoff(&RuntimeError.from_value/1)
    cutoff(&RuntimeError.equality_too_deep/0)
    cutoff(&RuntimeError.comparison_too_deep/0)
    cutoff(&Enumerable.reduce/3)
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff(&Enum.reduce/3)
    cutoff(&Enum.reject/2)
    cutoff(&Enum.any?/2)
    cutoff(&Value.split/2)
    cutoff(&Operators.merge_objects/3)

    termination_suffix(&Decimal.ordering_key/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.trim_coefficient_zeros/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.drop_leading_zeros/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.digit_tail/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.ascii_prefix/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.parsed_decimal/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Comparison.compare/4, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Flatten.run/2, ~LEAN"partial_fixpoint")
    termination_suffix(&FlattenWorklist.collect/3, ~LEAN"partial_fixpoint")
    termination_suffix(&FlattenWorklist.descend/3, ~LEAN"partial_fixpoint")

    law(flatten_applies_zero_and_one_depth(value, sibling),
      ensures:
        (
          items = [[[value]], [[sibling]]]

          {Flatten.run(items, 0), Flatten.run(items, 1), Flatten.run(items, {:number, -0.0})}
        ) ===
          {{:ok, {:array, [[[value]], [[sibling]]]}}, {:ok, {:array, [[value], [sibling]]}},
           {:ok, {:array, [[[value]], [[sibling]]]}}},
      proof: ~LEAN"exact ⟨1, fun depth enough => bounded_flatten_law depth enough _ _⟩"
    )

    law(production_flatten_visits_unbounded_array_forests(number),
      ensures:
        Flatten.run({:array, [[], [[{:number, number}]]]}, :unbounded) ===
          {:ok, {:array, [{:number, number}]}},
      proof: ~LEAN"exact ⟨0, fun depth _ => production_unbounded_forest_law depth number⟩"
    )

    law(bare_float_depth_orders_like_wrapped_depth(depth),
      requires: is_float(depth),
      ensures: Flatten.depth_order(depth) === Flatten.depth_order({:number, depth}),
      proof: ~LEAN"""
      cases depth <;> simp [«bare_float_depth_orders_like_wrapped_depth:requires/1»,
        Erlang.erlang.«is_float/1», Lynx.Term.true] at requires
      rename_i value
      unfold «bare_float_depth_orders_like_wrapped_depth:ensures/1»
      change (do
        let bare ← Elixir.BeamJQ.Flatten.«depth_order/1» (.float value)
        let wrapped ← Elixir.BeamJQ.Flatten.«depth_order/1» (number (.float value))
        Erlang.erlang.«=:=/2» bare wrapped) = _
      rw [show Elixir.BeamJQ.Flatten.«depth_order/1» (.float value) =
        Elixir.BeamJQ.Flatten.«depth_order/1» (number (.float value)) from rfl,
        flatten_wrapped_order, Lynx.Except.ok_bind, Lynx.Except.ok_bind]
      exact Erlang.erlang.«=:=/2_self» _
      """
    )

    law(depth_order_places_nan_and_negative_infinity_below_zero(special),
      requires: special in [:nan, :negative_infinity, :positive_infinity],
      ensures:
        Flatten.depth_order({:number, special}) ===
          if(special == :positive_infinity, do: :gt, else: :lt),
      proof: ~LEAN"""
      apply special_depth_order_law
      simp [«depth_order_places_nan_and_negative_infinity_below_zero:requires/1», Lynx.Term.true] at requires
      grind
      """
    )

    law(production_flatten_keeps_the_same_positive_infinite_depth(number),
      ensures:
        Flatten.run({:array, [[], [[{:number, number}]]]}, {:number, :positive_infinity}) ===
          {:ok, {:array, [{:number, number}]}},
      proof:
        ~LEAN"exact ⟨1, fun fuel enough => production_infinite_forest_law fuel enough number⟩"
    )

    law(bounded_flatten_matches_ordered_object_values(first, last, depth),
      requires: is_float(depth),
      ensures:
        Flatten.run(
          %Object{
            fields: %{"a" => [], "b" => {:array, [[{:number, last}]]}, "z" => [{:number, first}]},
            reverse_keys: ["b", "a", "z"]
          },
          depth
        ) === Flatten.run([[{:number, first}], [], {:array, [[{:number, last}]]}], depth),
      proof: ~LEAN"""
      refine ⟨1, fun fuel enough => ?_⟩
      obtain ⟨previous, rfl⟩ : ∃ previous, fuel = previous + 1 := ⟨fuel - 1, by omega⟩
      exact ordered_bare_float_law previous first last depth requires
      """
    )

    law(decimal_depth_compares_exactly_before_rounding_for_subtraction(cache),
      ensures:
        {Flatten.depth_order({:decimal, "1", -1000, true, -0.0}),
         Flatten.decrease({:decimal, "0", -1000, true, cache}),
         Flatten.decrease({:decimal, "1", -1000, false, 0.0}),
         Flatten.decrease({:decimal, "123456789123456789", 1000, false, cache})} ===
          {:lt, :leaf, {:ok, {:number, -1.0}}, {:ok, {:number, :positive_infinity}}},
      proof: ~LEAN"exact ⟨0, fun fuel _ => exact_decimal_depth_law fuel cache⟩"
    )

    law(parsed_depth_orders_underflows_before_subtracting(negative),
      requires: is_boolean(negative),
      ensures:
        case Decimal.parse(if(negative, do: "-1e-1000", else: "1e-1000")) do
          {:ok, value} ->
            if negative do
              Flatten.depth_order(value) === :lt
            else
              {Flatten.depth_order(value), Flatten.decrease(value)} ===
                {:gt, {:ok, {:number, -1.0}}}
            end
        end,
      proof: ~LEAN"""
      have choices : negative = Lynx.Term.true ∨ negative = Lynx.Term.false := by
        unfold «parsed_depth_orders_underflows_before_subtracting:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl
      · exact ⟨0, fun fuel _ => parsed_underflowed_depth_law fuel true⟩
      · exact ⟨0, fun fuel _ => parsed_underflowed_depth_law fuel false⟩
      """
    )

    law(ordinary_finite_arithmetic(operation, left, right),
      requires:
        operation in [:add, :subtract, :multiply, :divide] and is_float(left) and
          is_float(right) and (operation != :divide or right != 0.0) and
          is_float(rounded_operation(operation, left, right)),
      ensures:
        Number.binary(operation, {:number, left}, {:number, right}) ===
          {:ok, {:number, rounded_operation(operation, left, right)}},
      proof: ~LEAN"exact ordinary_finite_arithmetic_law operation left right requires"
    )

    law(nth_counter_uses_the_rounded_difference(index),
      requires: is_float(index) and is_float(index + -1.0),
      ensures:
        (
          remaining = index + -1.0
          expected = if remaining < 0.0, do: :select, else: {:continue, {:number, remaining}}
          Search.step_index({:number, index}) === expected
        ),
      proof: ~LEAN"exact nth_counter_law index requires"
    )

    law(limit_uses_rounded_count_to_update_the_pending_queue(count, id, later),
      requires: is_float(count) and is_float(count + -1.0),
      ensures:
        (
          remaining = count + -1.0
          pending = [{id, {:limit_remaining, {:number, count}}} | later]

          expected =
            if remaining > 0.0,
              do: [{id, {:limit_remaining, {:number, remaining}}} | later],
              else: later

          Limit.consume(pending, id, {:number, count}) === {:ok, expected}
        ),
      proof: ~LEAN"exact limit_countdown_law count id later requires"
    )

    law(adding_to_null_preserves_any_value(value),
      ensures: Operators.binary(:add, nil, value) === {:ok, value},
      proof: ~LEAN"exact null_addition_law value"
    )

    law(stepped_range_uses_rounded_binary64_addition(current, step),
      requires: is_float(current) and is_float(step) and is_float(current + step),
      ensures:
        Core.range_successor({:number, current}, {:lt, {:number, step}}) ===
          {:ok, {:number, current + step}},
      proof: ~LEAN"exact range_step_law current step requires"
    )

    law(unit_range_adds_one_to_the_current_number(current),
      requires: is_float(current) and is_float(current + 1.0),
      ensures:
        Core.range_successor({:number, current}, :unit) === {:ok, {:number, current + 1.0}},
      proof: ~LEAN"exact unit_range_step_law current requires"
    )

    law(stepped_range_stops_at_the_directional_boundary(current, bound, step),
      requires: is_float(current) and is_float(bound),
      ensures:
        {Core.range_finished?({:number, current}, {:number, bound}, {:lt, step}),
         Core.range_finished?({:number, current}, {:number, bound}, {:gt, step})} ===
          {current >= bound, current <= bound},
      proof: ~LEAN"exact range_boundary_law current bound step requires"
    )

    law(addition_concatenates_binary_strings(left, right),
      requires: is_binary(left) and is_binary(right),
      ensures: Operators.binary(:add, left, right) === {:ok, left <> right},
      proof: ~LEAN"exact binary_concatenation_law left right requires"
    )

    law(addition_concatenates_raw_and_tagged_arrays(left, right),
      ensures:
        {Operators.binary(:add, [left], {:array, [right]}),
         Operators.binary(:add, {:array, [left]}, [right])} ===
          {{:ok, {:array, [left, right]}}, {:ok, {:array, [left, right]}}},
      proof:
        ~LEAN"exact ⟨0, fun _ _ => by unfold Lynx.apply «addition_concatenates_raw_and_tagged_arrays:ensures/2»; exact Erlang.erlang.«=:=/2_self» _⟩"
    )

    law(negation_flips_wrapped_float_sign(value),
      requires: is_float(value),
      ensures:
        case Number.negate({:number, value}) do
          {:number, result} -> <<result::float>> === <<-value::float>>
        end,
      proof: ~LEAN"exact finite_negation_law value requires"
    )

    law(negation_exchanges_infinities_and_keeps_nan(special),
      requires: special in [:nan, :negative_infinity, :positive_infinity],
      ensures:
        Number.negate({:number, special}) ===
          case special do
            :nan -> {:number, :nan}
            :negative_infinity -> {:number, :positive_infinity}
            :positive_infinity -> {:number, :negative_infinity}
          end,
      proof: ~LEAN"""
      have choices : special = .atom "nan" ∨ special = .atom "negative_infinity" ∨ special = .atom "positive_infinity" := by
        simp [«negation_exchanges_infinities_and_keeps_nan:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl | rfl <;>
        simp [«negation_exchanges_infinities_and_keeps_nan:ensures/1», Elixir.BeamJQ.Number.«negate/1»,
          Elixir.BeamJQ.Number.«double/1».eq_def, Elixir.BeamJQ.Number.«opposite/1»]
      """
    )

    law(infinity_arithmetic(sign),
      requires: sign in [:positive_infinity, :negative_infinity],
      ensures:
        Number.binary(:add, {:number, :positive_infinity}, {:number, :negative_infinity}) ===
          {:ok, {:number, :nan}} and
          Number.binary(:add, {:number, :negative_infinity}, {:number, :negative_infinity}) ===
            {:ok, {:number, :negative_infinity}} and
          Number.binary(:subtract, {:number, sign}, {:number, sign}) ===
            {:ok, {:number, :nan}} and
          Number.binary(:multiply, {:number, sign}, {:number, -0.0}) ===
            {:ok, {:number, :nan}} and
          Number.binary(:multiply, {:number, :negative_infinity}, {:number, -2.0}) ===
            {:ok, {:number, :positive_infinity}} and
          Number.binary(:divide, {:number, :negative_infinity}, {:number, sign}) ===
            {:ok, {:number, :nan}} and
          Number.binary(:divide, {:number, :positive_infinity}, {:number, -2.0}) ===
            {:ok, {:number, :negative_infinity}} and
          Number.binary(:divide, {:number, -2.0}, {:number, :positive_infinity}) ===
            {:ok, {:number, -0.0}},
      proof: ~LEAN"""
      have choices : sign = .atom "positive_infinity" ∨ sign = .atom "negative_infinity" := by
        simp [«infinity_arithmetic:requires/1», Lynx.Term.true] at requires
        grind
      exact infinity_arithmetic_law sign choices
      """
    )

    law(dividing_by_either_zero(value),
      requires: is_float(value),
      ensures:
        Number.binary(:divide, {:number, value}, {:number, 0.0}) === {:error, :zero_divisor} and
          Number.binary(:divide, {:number, value}, {:number, -0.0}) === {:error, :zero_divisor},
      proof: ~LEAN"exact dividing_by_either_zero_law value requires"
    )

    law(remainder_rejects_truncated_zero(left, right),
      requires: is_float(left) and is_float(right) and trunc(right) == 0,
      ensures:
        Number.binary(:remainder, {:number, left}, {:number, right}) === {:error, :zero_divisor},
      proof: ~LEAN"exact remainder_rejects_truncated_zero_law left right requires"
    )

    law(remainder_with_nonfinite_values(sign),
      requires: sign in [:positive_infinity, :negative_infinity],
      ensures:
        Number.binary(:remainder, {:number, :positive_infinity}, {:number, 3.0}) ===
          {:ok, {:number, 1.0}} and
          Number.binary(:remainder, {:number, :negative_infinity}, {:number, 3.0}) ===
            {:ok, {:number, -2.0}} and
          Number.binary(:remainder, {:number, 5.0}, {:number, sign}) ===
            {:ok, {:number, 5.0}} and
          Number.binary(:remainder, {:number, :nan}, {:number, 0.0}) === {:ok, {:number, :nan}},
      proof: ~LEAN"""
      have choices : sign = .atom "positive_infinity" ∨ sign = .atom "negative_infinity" := by
        simp [«remainder_with_nonfinite_values:requires/1», Lynx.Term.true] at requires
        grind
      exact remainder_with_nonfinite_values_law sign choices
      """
    )
  end

  defp rounded_operation(:add, left, right), do: left + right
  defp rounded_operation(:subtract, left, right), do: left + -right
  defp rounded_operation(:multiply, left, right), do: left * right
  defp rounded_operation(:divide, left, right), do: left / right
end
