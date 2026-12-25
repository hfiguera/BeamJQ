defmodule BeamJQ.IEEEPathOrderLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{
    ArrayDeletion,
    Comparison,
    Decimal,
    Number,
    Object,
    ObjectDeletion,
    Ordering,
    Path,
    PathOrder,
    RuntimeError
  }

  alias BeamJQ.Evaluator.{ArraySearch, Extrema, Matching, OrderRuns}

  laws "IEEE fallback path sorting" do
    postlude("ieee_path_order_laws")

    # Extrema read parallel key and value lists. The field order laws cover
    # the separate entry-building path for sort, group and unique.
    cutoff(&Ordering.direct_entries/2)
    cutoff(&Ordering.field_entries/4)
    cutoff(&Enumerable.reduce/3)

    # These batches use scalar comparisons, array traversal, and the planning fallback.
    cutoff(&Comparison.compare_objects/4)
    cutoff(&Decimal.compare/2)
    cutoff(&Decimal.rounded_arithmetic_value/3)
    cutoff(&:erts_debug.same/2)
    cutoff(&Path.error/1)
    cutoff(&Path.array_indexes/4)
    cutoff(&ObjectDeletion.delete/2)
    cutoff(&Enum.slice/3)
    cutoff(&Enum.find/3)
    cutoff(&Enum.reduce/3)
    cutoff(&Object.drop/2)
    cutoff(&Path.string_slice/2)
    cutoff(&RuntimeError.invalid_index/2)
    cutoff(&RuntimeError.invalid_path_update/2)
    cutoff(&RuntimeError.invalid_path_delete/2)
    cutoff(&RuntimeError.invalid_deletion_path/1)
    cutoff(&RuntimeError.invalid_order/1)
    cutoff(&RuntimeError.invalid_order/2)
    cutoff(&RuntimeError.invalid_extremum/2)

    termination_suffix(&Ordering.field_keys/3, ~LEAN"partial_fixpoint")
    termination_suffix(&PathOrder.ordered_values?/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&PathOrder.singletons/1, ~LEAN"partial_fixpoint")
    termination_suffix(&PathOrder.merge_runs/1, ~LEAN"partial_fixpoint")
    termination_suffix(&PathOrder.merge_pairs/1, ~LEAN"partial_fixpoint")
    termination_suffix(&PathOrder.merge/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Comparison.compare/4, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")
    termination_suffix(&ArraySearch.seek/5, ~LEAN"partial_fixpoint")
    termination_suffix(&Extrema.scan/5, ~LEAN"partial_fixpoint")
    termination_suffix(&Matching.indices/5, ~LEAN"partial_fixpoint")
    termination_suffix(&Matching.window/4, ~LEAN"partial_fixpoint")
    termination_suffix(&OrderRuns.run_tail/4, ~LEAN"partial_fixpoint")
    termination_suffix(&OrderRuns.collect/4, ~LEAN"partial_fixpoint")
    termination_suffix(&:lists.fsplit_1/6, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:lists.fsplit_2/6, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:lists.fmergel/4, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:lists.fmerge2_1/5, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:lists.rfmerge2_1/5, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Path.take_deletion_group/3, ~LEAN"partial_fixpoint")
    termination_suffix(&Path.traverse_deletion/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Path.validate_paths/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Path.deletion_spans/4, ~LEAN"partial_fixpoint")
    termination_suffix(&Path.delete_keys/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Path.access/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Path.put/3, ~LEAN"partial_fixpoint")
    termination_suffix(&Path.array_at_position/2, ~LEAN"partial_fixpoint")
    termination_suffix(&List.duplicate/3, ~LEAN"partial_fixpoint")
    termination_suffix(&List.do_replace_at/3, ~LEAN"partial_fixpoint")
    termination_suffix(&ObjectDeletion.prepare/3, ~LEAN"partial_fixpoint")
    termination_suffix(&ObjectDeletion.normalize_path/2, ~LEAN"partial_fixpoint")
    termination_suffix(&ObjectDeletion.normalize_keys/1, ~LEAN"partial_fixpoint")
    termination_suffix(&ObjectDeletion.insert/2, ~LEAN"partial_fixpoint")
    termination_suffix(&ArrayDeletion.collect/2, ~LEAN"partial_fixpoint")
    termination_suffix(&ArrayDeletion.mark/3, ~LEAN"partial_fixpoint")
    termination_suffix(&ArrayDeletion.discard/3, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.without_at/2, ~LEAN"partial_fixpoint")

    # FieldExtrema proves the tie rules for arbitrary input lengths and keys.
    # These examples pin the static field and identity selector shapes.
    law(field_extrema_preserve_ties(first, last),
      ensures:
        (
          a = %{"v" => first}
          b = %{"k" => nil, "v" => last}
          sel = {:array, {:pipe, :iterate, {:array, {:access, "k"}}}}

          {Ordering.project(:min, [a, b], sel), Ordering.project(:max, {:array, [a, b]}, sel)} ===
            {{:ok, a}, {:ok, b}}
        ),
      proof: ~LEAN"exact field_extrema_law first last"
    )

    law(identity_extrema(value),
      requires: is_integer(value),
      ensures:
        (
          sel = {:array, {:pipe, :iterate, {:array, :identity}}}

          {Ordering.order(:min, [value]), Ordering.project(:max, [value], sel)} ===
            {{:ok, value}, {:ok, value}}
        ),
      proof: ~LEAN"exact identity_extrema_law value requires"
    )

    law(nested_comparison_reaches_first_differing_scalar(left, right),
      requires: is_integer(left) and is_integer(right),
      ensures:
        Comparison.compare_bounded({:array, [nil, true, ["é", left]]}, [
          nil,
          true,
          {:array, ["é", right]}
        ]) ===
          cond do
            left < right -> :lt
            left > right -> :gt
            true -> :eq
          end,
      proof: ~LEAN"exact nested_comparison_law left right requires"
    )

    law(direct_key_order_matches_singleton_arrays(left, right),
      requires: Ordering.direct_key?(left) and Ordering.direct_key?(right),
      ensures:
        Comparison.compare_bounded({:array, [left]}, {:array, [right]}) != :gt ===
          left <= right,
      proof: ~LEAN"exact direct_key_order_law left right requires"
    )

    law(sort_by_keeps_tied_nested_keys_in_input_order(first, second, third),
      ensures:
        Ordering.order_by(:sort, [first, second, third], {:array, [[nil, 2], [nil, 1], [nil, 1]]}) ===
          {:ok, {:array, [second, third, first]}},
      proof: ~LEAN"exact sort_by_nested_keys_law first second third"
    )

    law(sort_by_orders_binary_keys_and_preserves_ties(first, second, third),
      ensures:
        Ordering.order_by(
          :sort,
          [first, second, third],
          {:array, [{:array, ["é\0"]}, {:array, ["é"]}, {:array, ["é"]}]}
        ) ===
          {:ok, {:array, [second, third, first]}},
      proof: ~LEAN"exact sort_by_binary_keys_law first second third"
    )

    law(sort_by_with_cyclic_keys_follows_the_otp_sort(first, second, third),
      ensures:
        cyclic_keys_compare_forward?() and
          Ordering.order_by(:sort, [first, second, third], {:array, cyclic_keys()}) ===
            {:ok, {:array, [third, second, first]}},
      proof: ~LEAN"exact cyclic_sort_law first second third"
    )

    law(nested_comparison_orders_wrapped_floats(left, right),
      requires: is_float(left) and is_float(right),
      ensures:
        Comparison.compare_bounded({:array, [nil, true, ["é", {:number, left}]]}, [
          nil,
          true,
          {:array, ["é", {:number, right}]}
        ]) ===
          cond do
            left < right -> :lt
            left > right -> :gt
            true -> :eq
          end,
      proof: ~LEAN"exact nested_wrapped_floats_law left right requires"
    )

    law(mixed_numeric_ties_continue_to_the_next_element(tagged),
      requires: is_boolean(tagged),
      ensures:
        Comparison.compare_bounded(
          if(tagged,
            do: {:array, [nil, [9_007_199_254_740_993, 0]]},
            else: [nil, [9_007_199_254_740_993, 0]]
          ),
          [nil, {:array, [{:number, 9_007_199_254_740_992.0}, 1]}]
        ) === :lt and
          Comparison.compare_bounded(
            [nil, {:array, [{:number, 9_007_199_254_740_992.0}, 1]}],
            if(tagged,
              do: {:array, [nil, [9_007_199_254_740_993, 0]]},
              else: [nil, [9_007_199_254_740_993, 0]]
            )
          ) === :gt,
      proof: ~LEAN"""
      have choices : tagged = Lynx.Term.true ∨ tagged = Lynx.Term.false := by
        unfold «mixed_numeric_ties_continue_to_the_next_element:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl
      · exact mixed_numeric_ties_law true
      · exact mixed_numeric_ties_law false
      """
    )

    law(nested_nonfinite_order_uses_the_numeric_then_trailing_key(trailing),
      requires: is_boolean(trailing),
      ensures:
        {Comparison.compare_bounded(nonfinite_key(:nan, trailing), nonfinite_key(:nan, false)),
         Comparison.compare_bounded(
           nonfinite_key(:positive_infinity, false),
           nonfinite_key(:positive_infinity, true)
         ),
         Comparison.compare_bounded(
           nonfinite_key(:negative_infinity, trailing),
           nonfinite_key(0.0, false)
         )} === {:lt, :lt, :lt},
      proof: ~LEAN"""
      have choices : trailing = Lynx.Term.true ∨ trailing = Lynx.Term.false := by
        unfold «nested_nonfinite_order_uses_the_numeric_then_trailing_key:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl
      · exact nested_nonfinite_order_law true
      · exact nested_nonfinite_order_law false
      """
    )

    law(production_extrema_scan_nonfinite_keys(first_nan, low, high, finite, last_nan),
      ensures:
        (
          keys = [
            nonfinite_key(:nan, false),
            nonfinite_key(:negative_infinity, false),
            nonfinite_key(:positive_infinity, false),
            nonfinite_key(0.0, false),
            nonfinite_key(:nan, true)
          ]

          values = [first_nan, low, high, finite, last_nan]

          Extrema.select(:min, values, keys, &Comparison.compare_bounded/2) === {:ok, last_nan} and
            Extrema.select(:max, values, keys, &Comparison.compare_bounded/2) === {:ok, high}
        ),
      proof: ~LEAN"exact ⟨0, fun depth _ => nonfinite_extrema_law depth _ _ _ _ _⟩"
    )

    law(production_extrema_keep_original_tied_values(first, last),
      ensures:
        Extrema.select(
          :min,
          [first, last],
          [[nil, 1], {:array, [nil, 1]}],
          &Comparison.compare_bounded/2
        ) ===
          {:ok, first} and
          Extrema.select(
            :max,
            [first, last],
            [[nil, 1], {:array, [nil, 1]}],
            &Comparison.compare_bounded/2
          ) ===
            {:ok, last},
      proof: ~LEAN"exact ⟨0, fun depth _ => production_extrema_ties_law depth _ _⟩"
    )

    law(production_searches_single_integer(value, target),
      requires: is_integer(value) and is_integer(target),
      ensures:
        ArraySearch.search({value}, target, &Comparison.compare_bounded/2) ===
          {:ok,
           {:number,
            cond do
              target < value -> -1
              value < target -> -2
              true -> 0
            end}},
      proof:
        ~LEAN"exact ⟨0, fun depth _ => production_search_single_integer_law depth _ _ requires⟩"
    )

    law(numeric_indices_find_overlaps_and_reject_nan(start),
      requires: is_integer(start),
      ensures:
        (
          items = [1, 1, {:number, 1.0}, {:number, :nan}]

          {Matching.indices(items, [{:number, 1.0}, 1], start, [], &Comparison.equal_bounded/2),
           Matching.indices(items, [{:number, :nan}], start, [], &Comparison.equal_bounded/2)}
        ) ===
          {{:ok, {:array, [start, start + 1]}}, {:ok, {:array, []}}},
      proof: ~LEAN"""
      cases start <;> simp [«numeric_indices_find_overlaps_and_reject_nan:requires/1», Erlang.erlang.«is_integer/1», Lynx.Term.true, Lynx.Term.false] at requires
      rename_i index
      exact ⟨0, fun depth _ => numeric_indices_law depth index⟩
      """
    )

    law(numeric_runs_keep_first_signed_zero(first, second, third),
      ensures:
        (
          entries = [
            {{:number, -0.0}, first},
            {{:number, 0.0}, second},
            {{:number, :positive_infinity}, third}
          ]

          {OrderRuns.collect(:group, entries, &Comparison.equal_bounded/2),
           OrderRuns.collect(:unique, entries, &Comparison.equal_bounded/2)}
        ) ===
          {[{:array, [first, second]}, {:array, [third]}], [first, third]},
      proof: ~LEAN"exact ⟨0, fun depth _ => numeric_runs_law depth _ _ _⟩"
    )

    law(otp_sort_keeps_interleaved_ties(first, second, third, fourth),
      ensures:
        :lists.sort(&key_before?/2, [{2, first}, {1, second}, {2, third}, {1, fourth}]) ===
          [{1, second}, {1, fourth}, {2, first}, {2, third}],
      proof: ~LEAN"exact ⟨0, fun depth _ => otp_interleaved_ties_law depth _ _ _ _⟩"
    )

    law(orders_ieee_paths(first_nan_tail, second_nan_tail),
      ensures:
        PathOrder.sort([
          [{:number, :positive_infinity}],
          [{:number, :nan}, first_nan_tail],
          [{:number, 1.5}],
          [{:number, :nan}, second_nan_tail],
          [{:number, :negative_infinity}],
          [{:number, -0.5}]
        ]) === [
          [{:number, :nan}, first_nan_tail],
          [{:number, :nan}, second_nan_tail],
          [{:number, :negative_infinity}],
          [{:number, -0.5}],
          [{:number, 1.5}],
          [{:number, :positive_infinity}]
        ],
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => orders_ieee_paths depth _ _⟩
      """
    )

    law(deletes_ieee_aliases(unrelated, inner, inner_length),
      requires: length(inner) === inner_length,
      ensures:
        Path.delete(
          {:array, [unrelated, {:array, inner}]},
          {:array,
           [
             [1, 1],
             [{:number, :nan}],
             [0],
             [{:number, :positive_infinity}],
             [-1, 0],
             [{:number, :negative_infinity}]
           ]}
        ) === {:ok, {:array, [{:array, without_at(without_at(inner, 0), 1)}]}, true},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => deletes_ieee_aliases depth _ _ _ requires⟩
      """
    )

    law(deletes_signed_aliases(preceding, inner, suffix, position, trailing, inner_length),
      requires:
        length(preceding) === position and length(suffix) === trailing and
          length(inner) === inner_length and position <= 536_870_911 and trailing <= 2_147_483_647,
      ensures:
        Path.delete(
          {:array, preceding ++ [{:array, inner} | suffix]},
          {:array, [[position, {:number, :nan}, 0], [position, 1], [-(trailing + 1), 0]]}
        ) ===
          {:ok, {:array, preceding ++ [{:array, without_at(without_at(inner, 0), 1)} | suffix]},
           true},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => deletes_signed_aliases depth _ _ _ _ _ _ requires⟩
      """
    )

    law(deletes_two_unsorted_signed_aliases(left, sibling, right, left_length, right_length),
      requires: length(left) === left_length and length(right) === right_length,
      ensures:
        Path.delete(
          {:array, [{:array, left}, sibling, {:array, right}]},
          {:array, [[-3, {:number, 0.5}], [2, 1], [-1, 0], [0, 1]]}
        ) ===
          {:ok,
           {:array,
            [
              {:array, without_at(without_at(left, 0), 1)},
              sibling,
              {:array, without_at(without_at(right, 0), 1)}
            ]}, true},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => deletes_two_unsorted_signed_aliases depth _ _ _ _ _ requires⟩
      """
    )

    law(deletes_ieee_fractional_aliases(inner, siblings, inner_length, sibling_count),
      requires: length(inner) === inner_length and length(siblings) === sibling_count,
      ensures:
        Path.delete(
          {:array, [{:array, inner} | siblings]},
          {:array, [[0, 1], [{:number, -0.5}, 0], [{:number, :nan}, 0]]}
        ) === {:ok, {:array, [{:array, without_at(without_at(inner, 0), 1)} | siblings]}, true},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => deletes_ieee_fractional_aliases depth _ _ _ _ requires⟩
      """
    )

    law(deletes_inside_ieee_slice(items, size),
      requires: length(items) === size,
      ensures:
        Path.delete(
          {:array, items},
          {:array,
           [
             [Path.slice_key({:number, :nan}, {:number, :positive_infinity}), 1],
             [2],
             [{:number, :nan}]
           ]}
        ) === {:ok, {:array, without_at(without_at(items, 1), 2)}, true},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => deletes_inside_ieee_slice depth _ _ requires⟩
      """
    )

    law(deletes_full_ieee_slice(items, size),
      requires: length(items) === size,
      ensures:
        Path.delete(
          {:array, items},
          {:array,
           [
             [Path.slice_key({:number, :negative_infinity}, {:number, :nan})]
           ]}
        ) === {:ok, {:array, []}, true},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => deletes_full_ieee_slice depth _ _ requires⟩
      """
    )
  end

  defp cyclic_keys do
    [
      {:array, [{:number, 9_007_199_254_740_992.0}, 1]},
      {:array, [9_007_199_254_740_993, 0]},
      {:array, [9_007_199_254_740_992, 2]}
    ]
  end

  defp cyclic_keys_compare_forward? do
    [rounded, higher, lower] = cyclic_keys()

    Comparison.compare_bounded(lower, higher) == :lt and
      Comparison.compare_bounded(higher, rounded) == :lt and
      Comparison.compare_bounded(rounded, lower) == :lt
  end

  defp nonfinite_key(value, trailing), do: [nil, [{:number, value}, trailing]]

  defp without_at([], _index), do: []
  defp without_at([_ | tail], 0), do: tail
  defp without_at([head | tail], index), do: [head | without_at(tail, index - 1)]
  defp key_before?({key, _}, {other, _}), do: key <= other
end
