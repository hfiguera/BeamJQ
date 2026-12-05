defmodule BeamJQ.ObjectDeletionLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{
    ArrayDeletion,
    Comparison,
    Decimal,
    Number,
    Object,
    ObjectDeletion,
    Path,
    PathOrder,
    RuntimeError
  }

  laws "object and array deletions" do
    postlude("object_deletion_laws")

    # The trie and the sorted fallback's array primitives have separate laws.
    cutoff(&Path.error/1)
    cutoff(&Path.array_indexes/4)
    cutoff(&Enum.slice/3)
    cutoff(&Enum.find/3)
    cutoff(&Enum.reduce/3)
    cutoff(&Object.drop/2)
    cutoff(&List.to_string/1)
    cutoff(&String.to_charlist/1)
    cutoff(&Decimal.rounded_arithmetic_value/3)
    cutoff(&Decimal.compare/2)
    cutoff(&Comparison.compare_objects/4)
    cutoff(&:erts_debug.same/2)
    cutoff(&PathOrder.sort_unordered/1)
    cutoff(&RuntimeError.invalid_index/2)
    cutoff(&RuntimeError.invalid_path_update/2)
    cutoff(&RuntimeError.invalid_path_delete/2)
    cutoff(&RuntimeError.invalid_deletion_path/1)

    termination_suffix(&PathOrder.ordered_values?/1, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&PathOrder.singletons/1, ~LEAN"partial_fixpoint")
    termination_suffix(&PathOrder.merge_runs/1, ~LEAN"partial_fixpoint")
    termination_suffix(&PathOrder.merge_pairs/1, ~LEAN"partial_fixpoint")
    termination_suffix(&PathOrder.merge/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Comparison.compare/4, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")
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
    termination_suffix(&ObjectDeletion.integer_edits?/1, ~LEAN"partial_fixpoint")
    termination_suffix(&ObjectDeletion.insert/2, ~LEAN"partial_fixpoint")
    termination_suffix(&ObjectDeletion.delete/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&ObjectDeletion.removes_key?/1, ~LEAN"partial_fixpoint")
    termination_suffix(&ObjectDeletion.keep_keys/2, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.planned_relation/2, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.probe/2, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.prefix?/2, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.relation/3, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.mixed_probe/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&__MODULE__.at/2, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.remap/3, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&__MODULE__.locate/5, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&__MODULE__.slots_match?/5, ~LEAN"partial_fixpoint")
    termination_suffix(&ArrayDeletion.collect/2, ~LEAN"partial_fixpoint")
    termination_suffix(&ArrayDeletion.mark/3, ~LEAN"partial_fixpoint")
    termination_suffix(&ArrayDeletion.discard/3, ~LEAN"partial_fixpoint")

    law(planner_matches_requested_prefixes(paths, query),
      requires: match?({:ok, _}, ObjectDeletion.prepare(paths, 10_000)),
      expects:
        case ObjectDeletion.prepare(paths, 10_000) do
          {:ok, plan} -> planned_relation(plan, query) === relation(paths, query)
          :fallback -> false
        end,
      proof: ~LEAN"exact direct_planner_law paths query requires"
    )

    law(planner_defers_nonempty_paths_when_the_depth_budget_is_zero(key, remaining),
      expects: ObjectDeletion.prepare([[key] | remaining], 0) === :fallback,
      proof: ~LEAN"exact direct_depth_fallback_law key remaining"
    )

    law(traversal_respects_object_field_removals(root, plan, key, rest, observed),
      requires:
        case ObjectDeletion.delete(root, plan) do
          {:ok, _, _} -> probe(root, [key | rest]) === observed
          _other -> false
        end,
      expects:
        case ObjectDeletion.delete(root, plan) do
          {:ok, updated, _} ->
            case planned_relation(plan, [key | rest]) do
              :keep -> probe(updated, [key | rest]) === observed
              :remove -> probe(updated, [key | rest]) === :missing
              _descendant -> true
            end

          :fallback ->
            false
        end,
      proof: ~LEAN"exact direct_field_law root plan key rest observed requires"
    )

    law(traversal_preserves_surviving_mixed_paths(root, plan, path, observed),
      requires:
        case {ObjectDeletion.delete(root, plan), remap(root, plan, path)} do
          {{:ok, _, _}, {:ok, _}} -> mixed_probe(root, path) === observed
          _other -> false
        end,
      expects:
        case ObjectDeletion.delete(root, plan) do
          {:ok, updated, _} ->
            case remap(root, plan, path) do
              {:ok, mapped} -> mixed_probe(updated, mapped) === observed
              :affected -> false
            end

          :fallback ->
            false
        end,
      proof: ~LEAN"exact direct_mixed_path_law root plan path observed requires"
    )

    law(traversal_uses_original_array_slots(items, plan, size),
      requires:
        length(items) === size and is_map(plan) and
          match?({:ok, {:array, _}, _}, ObjectDeletion.delete({:array, items}, plan)),
      expects:
        case ObjectDeletion.delete({:array, items}, plan) do
          {:ok, {:array, updated}, _} -> slots_match?(items, updated, plan, 0, -size)
          _other -> false
        end,
      proof: ~LEAN"exact direct_array_slots_law items plan size requires"
    )

    law(traversal_defers_conflicting_signed_aliases(item),
      expects:
        ObjectDeletion.delete({:array, [item]}, %{0 => :remove, -1 => :remove}) === :fallback,
      proof: ~LEAN"exact direct_alias_fallback_law item"
    )

    termination_suffix(&__MODULE__.span_list?/1, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.covered?/2, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.slice_survivors/3, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.fractional_survivors/4, ~LEAN"partial_fixpoint")

    law(removes_requested(root, paths, key, rest),
      requires:
        object_deletion_succeeds?(root, paths) and relation(paths, [key | rest]) === :remove,
      expects: probe_deleted(root, paths, [key | rest]) === :missing,
      proof: ~LEAN"""
      exact removes_requested_law root paths key rest requires
      """
    )

    law(preserves_unrelated(root, paths, key, rest, observed),
      requires:
        object_deletion_succeeds?(root, paths) and relation(paths, [key | rest]) === :keep and
          probe(root, [key | rest]) === observed,
      expects: probe_deleted(root, paths, [key | rest]) === observed,
      proof: ~LEAN"""
      exact preserves_unrelated_law root paths key rest observed requires
      """
    )

    law(preserves_mixed_path(root, paths, observed_path, observed),
      requires:
        object_deletion_succeeds?(root, paths) and
          surviving_path?(root, paths, observed_path) and
          mixed_probe(root, observed_path) === observed,
      expects: probe_survivor(root, paths, observed_path) === observed,
      proof: ~LEAN"""
      exact preserves_mixed_path_law root paths observed_path observed requires
      """
    )

    law(uses_original_indices(items, paths, original_length),
      requires: length(items) === original_length and array_deletion_succeeds?(items, paths),
      expects: original_indices?({:array, items}, paths),
      proof: ~LEAN"""
      exact uses_original_indices_law items paths original_length requires
      """
    )

    law(keeps_slots_outside_slices(items, spans, size),
      requires: length(items) === size and span_list?(spans),
      expects: ArrayDeletion.discard(items, spans) === slice_survivors(items, spans, 0),
      proof: ~LEAN"""
      exact slice_survivor_law items spans size requires
      """
    )

    law(deletes_aliased_slot_once(items, spans, index, size),
      requires: length(items) === size and valid_alias?(index, size) and span_list?(spans),
      expects:
        discard_aliases(items, spans, index, size) ===
          slice_survivors(items, [{index, index + 1} | spans], 0),
      proof: ~LEAN"""
      exact aliased_slot_law items spans index size requires
      """
    )

    law(keeps_alias_groups_distinct(index, size),
      requires: valid_alias?(index, size),
      expects:
        not Path.same_deletion_group?(index - size, index) and
          ArrayDeletion.position(index - size, size) === ArrayDeletion.position(index, size),
      proof: ~LEAN"""
      exact distinct_alias_groups_law index size requires
      """
    )

    law(clips_integral_slice(items, first, last, size),
      requires: length(items) === size and is_integer(first) and is_integer(last),
      expects:
        discard_integral_slice(items, first, last, size) ===
          slice_survivors(items, [{relative_bound(first, size), relative_bound(last, size)}], 0),
      proof: ~LEAN"""
      exact clips_integral_slice_law items first last size requires
      """
    )

    law(sorts_unsigned_and_signed_paths(value),
      requires: is_integer(value),
      expects:
        PathOrder.sort([[0, value], {:array, [0]}, [1, value], [0], [-1, value]]) ===
          [[-1, value], {:array, [0]}, [0], [0, value], [1, value]],
      proof: ~LEAN"""
      exact sorts_signed_law value requires
      """
    )

    law(sequential_nested_aliases(unrelated, first, second, third, suffix, size),
      requires: length(suffix) === size,
      expects:
        Path.delete_sorted({:array, [unrelated, {:array, [first, second, third | suffix]}]}, [
          [-1, 0],
          [0],
          [1, 1]
        ]) ===
          {:ok, {:array, [{:array, [second | suffix]}]}, true},
      proof: ~LEAN"""
      exact sequential_alias_law unrelated first second third suffix size requires
      """
    )

    law(unsorted_nested_aliases(unrelated, first, second, third, suffix, size),
      requires: length(suffix) === size,
      expects:
        Path.delete_mixed({:array, [unrelated, {:array, [first, second, third | suffix]}]}, [
          [1, 1],
          [0],
          [-1, 0]
        ]) ===
          {:ok, {:array, [{:array, [second | suffix]}]}, true},
      proof: ~LEAN"""
      exact sorts_then_traverses unrelated first second third suffix size requires
      """
    )

    law(fractional_slice_traversal(first, second, third),
      expects:
        Path.delete_sorted(
          {:array, [first, second, third]},
          [[Path.slice_key(0.5, 1.5), 1]]
        ) === {:ok, {:array, [first, third]}, true},
      proof: ~LEAN"""
      exact fractional_slice_law first second third
      """
    )

    law(negative_fractional_slice_traversal(first, second, third, start, stop),
      requires:
        is_float(start) and is_float(stop) and start < 0 and stop < 0 and
          3 + start === 0.5 and 3 + stop === 1.5,
      expects:
        Path.delete_sorted(
          {:array, [first, second, third]},
          [[Path.slice_key(start, stop), 1]]
        ) === {:ok, {:array, [first, third]}, true},
      proof: ~LEAN"""
      exact negative_fractional_slice_law first second third start stop requires
      """
    )

    law(negative_fractional_fixture(first, second, third),
      expects:
        Path.delete_sorted(
          {:array, [first, second, third]},
          [[Path.slice_key(-2.5, -1.5), 1]]
        ) === {:ok, {:array, [first, third]}, true},
      proof: ~LEAN"""
      exact verified_negative_fixture first second third
      """
    )

    law(keeps_fractional_survivors(items, first, last, size),
      requires: length(items) === size and is_float(first) and is_float(last),
      expects:
        ArrayDeletion.discard(items, [ArrayDeletion.slice_span(first, last)]) ===
          fractional_survivors(items, first, last, 0),
      proof: ~LEAN"""
      exact fractional_survivors_law items first last size requires
      """
    )
  end

  defp fractional_survivors([], _first, _last, _position), do: []

  defp fractional_survivors([value | rest], first, last, position) do
    tail = fractional_survivors(rest, first, last, position + 1)
    if first < position + 1 and position < last, do: tail, else: [value | tail]
  end

  defp valid_alias?(index, size),
    do: is_integer(index) and is_integer(size) and 0 <= index and index < size

  defp discard_integral_slice(items, first, last, size) do
    first = ArrayDeletion.clip_bound(first, size)
    last = ArrayDeletion.clip_bound(last, size)
    ArrayDeletion.discard(items, [ArrayDeletion.slice_span(first, last)])
  end

  defp relative_bound(bound, size), do: if(bound < 0, do: bound + size, else: bound)

  defp discard_aliases(items, spans, index, size) do
    positive = ArrayDeletion.index_span(index, 0)
    negative = ArrayDeletion.index_span(index - size, size)
    ArrayDeletion.discard(items, [positive, negative | spans])
  end

  defp span_list?([]), do: true

  defp span_list?([{first, last} | rest]) when is_integer(first) and is_integer(last),
    do: span_list?(rest)

  defp span_list?(_other), do: false

  defp slice_survivors([], _spans, _position), do: []

  defp slice_survivors([item | rest], spans, position) do
    tail = slice_survivors(rest, spans, position + 1)
    if covered?(spans, position), do: tail, else: [item | tail]
  end

  defp covered?([], _position), do: false

  defp covered?([{first, last} | rest], position),
    do: (first <= position and position < last) or covered?(rest, position)

  test "object deletion laws cover overlapping requests and null-valued fields" do
    person = %Object{} |> Object.put("name", "Ada") |> Object.put("note", nil)

    root =
      %Object{}
      |> Object.put("person", person)
      |> Object.put("gone", person)
      |> Object.put("tail", nil)

    paths = [
      ["gone", "note"],
      {:array, ["person", "note"]},
      ["missing"],
      ["gone"],
      ["person", "note"]
    ]

    assert removes_requested(root, paths, "person", ["note"])
    assert removes_requested(root, paths, "gone", ["name"])
    assert preserves_unrelated(root, paths, "person", ["name"], {:present, "Ada"})
    assert preserves_unrelated(root, paths, "tail", [], {:present, nil})
    assert removes_requested(root, [{:array, []}], "person", ["name"])

    assert planner_matches_requested_prefixes(paths, ["gone", "name"])
    assert planner_matches_requested_prefixes(Enum.reverse(paths), ["person"])
    assert planner_matches_requested_prefixes(paths, ["tail"])
    assert planner_defers_nonempty_paths_when_the_depth_budget_is_zero("gone", paths)
    assert {:ok, plan} = ObjectDeletion.prepare(paths, 10_000)

    assert traversal_respects_object_field_removals(
             root,
             plan,
             "gone",
             ["name"],
             {:present, "Ada"}
           )

    assert traversal_respects_object_field_removals(root, plan, "tail", [], {:present, nil})

    assert {:ok, updated, true} = Path.delete(root, {:array, paths})
    assert Object.keys(updated) == ["person", "tail"]
  end

  test "array deletions use the original slots within mixed paths" do
    row = %Object{} |> Object.put("name", "Ada") |> Object.put("note", nil)
    tail = %Object{} |> Object.put("note", nil)
    items = [:a, row, :c, tail]
    root = %Object{} |> Object.put("rows", {:array, items}) |> Object.put("meta", 1)
    paths = [[0], [-2], [1, "note"], [-1, "note"]]
    mixed = [["rows", 0], ["rows", -2], ["rows", 1, "note"], ["rows", -1, "note"]]

    assert uses_original_indices(items, paths, 4)
    assert preserves_mixed_path(root, mixed, ["rows", 1, "name"], {:present, "Ada"})
    assert preserves_mixed_path(root, mixed, ["meta"], {:present, 1})

    assert {:ok, array_plan} = ObjectDeletion.prepare(paths, 10_000)
    assert traversal_uses_original_array_slots(items, array_plan, 4)
    assert {:ok, mixed_plan} = ObjectDeletion.prepare(mixed, 10_000)

    assert traversal_preserves_surviving_mixed_paths(
             root,
             mixed_plan,
             ["rows", 1, "name"],
             {:present, "Ada"}
           )

    assert {:ok, {:array, [updated_row, updated_tail]}, true} =
             Path.delete({:array, items}, paths)

    assert Object.keys(updated_row) == ["name"]
    assert Object.keys(updated_tail) == []
  end

  test "positive and negative aliases preserve jq's separate nested deletion groups" do
    item = {:array, [6, 7, 8]}
    input = {:array, [item]}

    assert traversal_defers_conflicting_signed_aliases(item)

    assert {:ok, {:array, [{:array, [7]}]}, true} =
             Path.delete(input, [[-1, 0], [0, 1]])
  end

  test "slice and alias laws cover overlapping and empty spans" do
    items = [:a, :b, :c, :d, :e, :f, :g]
    spans = [{1, 4}, {3, 6}, {0, 0}, {5, 2}]

    assert keeps_slots_outside_slices(items, spans, 7)
    assert deletes_aliased_slot_once(items, spans, 6, 7)
    assert keeps_alias_groups_distinct(6, 7)
    assert clips_integral_slice(items, -100, -4, 7)
    assert clips_integral_slice(items, 5, 2, 7)

    paths = [[Path.slice_key(1, 4)], [Path.slice_key(3, -1)], [-1], [6]]
    assert {:ok, {:array, [:a]}, true} = Path.delete({:array, items}, paths)
  end

  test "sorted traversal defers terminal slots and splices edited fractional slices" do
    assert sequential_nested_aliases(10, 6, 7, 8, [9], 1)
    assert sorts_unsigned_and_signed_paths(4)
    assert unsorted_nested_aliases(10, 6, 7, 8, [9], 1)
    assert fractional_slice_traversal(0, 1, 2)
    assert negative_fractional_slice_traversal(0, 1, 2, -2.5, -1.5)
    assert negative_fractional_fixture(0, 1, 2)
    assert keeps_fractional_survivors([0, 1, 2], 0.5, 1.5, 3)
    assert keeps_fractional_survivors([0, 1, 2], 1.25, 1.75, 3)

    assert {:ok, {:array, [{:array, [7, 9]}]}, true} =
             Path.delete({:array, [10, {:array, [6, 7, 8, 9]}]}, [[1, 1], [0], [-1, 0]])

    assert {:ok, {:array, [0, 2]}, true} =
             Path.delete({:array, [0, 1, 2]}, [[Path.slice_key(0.5, 1.5), 1]])
  end

  defp surviving_path?(root, paths, observed_path) do
    case ObjectDeletion.prepare(paths, 10_000) do
      {:ok, plan} -> match?({:ok, _}, remap(root, plan, observed_path))
      :fallback -> false
    end
  end

  defp probe_survivor(root, paths, observed_path) do
    with {:ok, plan} <- ObjectDeletion.prepare(paths, 10_000),
         {:ok, mapped} <- remap(root, plan, observed_path),
         {:ok, updated, _changed?} <- Path.delete(root, {:array, paths}) do
      mixed_probe(updated, mapped)
    end
  end

  defp mixed_probe(value, []), do: {:present, value}

  defp mixed_probe({:array, items}, [index | rest]) when is_integer(index),
    do: probe_element(items, index, rest)

  defp mixed_probe(items, [index | rest]) when is_list(items) and is_integer(index),
    do: probe_element(items, index, rest)

  defp mixed_probe(value, [key | rest]) do
    case probe(value, [key]) do
      {:present, child} -> mixed_probe(child, rest)
      :missing -> :missing
    end
  end

  defp mixed_probe(_value, _path), do: :missing

  defp probe_element(items, index, rest) do
    case at(items, index) do
      {:ok, value} -> mixed_probe(value, rest)
      :missing -> :missing
    end
  end

  defp at([item | _rest], 0), do: {:ok, item}
  defp at([_item | rest], index) when index > 0, do: at(rest, index - 1)
  defp at(_items, _index), do: :missing

  defp remap(_value, :remove, _path), do: :affected
  defp remap(_value, nil, path), do: {:ok, path}
  defp remap(nil, _plan, path), do: {:ok, path}
  defp remap(_value, plan, path) when map_size(plan) == 0, do: {:ok, path}

  defp remap({:array, items}, plan, path), do: remap_array(items, plan, path)

  defp remap(items, plan, path) when is_list(items), do: remap_array(items, plan, path)

  defp remap(%Object{fields: fields}, plan, [key | rest]) when is_map(fields) do
    remap_child(Map.get(fields, key), Map.get(plan, key), key, rest)
  end

  defp remap(_value, _plan, _path), do: :affected

  defp remap_child(child, edit, key, rest) do
    case remap(child, edit, rest) do
      {:ok, path} -> {:ok, [key | path]}
      :affected -> :affected
    end
  end

  defp remap_array(items, plan, [index | rest]) when is_integer(index) do
    case locate(items, plan, index, 0, -length(items)) do
      {:ok, child, edit, mapped} -> remap_child(child, edit, mapped, rest)
      :affected -> :affected
    end
  end

  defp remap_array(_items, _plan, _path), do: :affected

  defp requested_edit(plan, position, from_end) do
    positive = Map.get(plan, position)
    negative = Map.get(plan, from_end)

    cond do
      positive === nil -> negative
      negative === nil -> positive
      true -> :fallback
    end
  end

  # The source offset counts every original slot. The mapped offset counts
  # survivors only. Paths observed by the law use nonnegative source offsets.
  defp locate([], _plan, _offset, _position, _from_end), do: :affected

  defp locate([item | _rest], plan, 0, position, from_end) do
    case requested_edit(plan, position, from_end) do
      :fallback -> :affected
      :remove -> :affected
      edit -> {:ok, item, edit, 0}
    end
  end

  defp locate([_item | rest], plan, offset, position, from_end) do
    case requested_edit(plan, position, from_end) do
      :fallback -> :affected
      edit -> locate_next(rest, plan, offset, position, from_end, edit !== :remove)
    end
  end

  defp locate_next(rest, plan, offset, position, from_end, keeps_slot?) do
    case locate(rest, plan, offset - 1, position + 1, from_end + 1) do
      {:ok, child, edit, offset} ->
        {:ok, child, edit, if(keeps_slot?, do: offset + 1, else: offset)}

      :affected ->
        :affected
    end
  end

  defp original_indices?({:array, items} = array, paths) do
    case ObjectDeletion.prepare(paths, 10_000) do
      {:ok, plan} ->
        case Path.delete(array, {:array, paths}) do
          {:ok, {:array, updated}, _changed?} ->
            slots_match?(items, updated, plan, 0, -length(items))

          _other ->
            false
        end

      :fallback ->
        false
    end
  end

  defp slots_match?([], [], _plan, _position, _from_end), do: true

  defp slots_match?([item | rest], updated, plan, position, from_end) do
    case requested_edit(plan, position, from_end) do
      :remove ->
        slots_match?(rest, updated, plan, position + 1, from_end + 1)

      edit ->
        case updated do
          [next | tail] ->
            (edit !== nil or item === next) and
              slots_match?(rest, tail, plan, position + 1, from_end + 1)

          _invalid ->
            false
        end
    end
  end

  defp slots_match?(_items, _updated, _plan, _position, _from_end), do: false

  defp array_deletion_succeeds?(items, paths) do
    case ObjectDeletion.prepare(paths, 10_000) do
      {:ok, %{} = plan} ->
        match?({:ok, {:array, _}, _}, ObjectDeletion.delete({:array, items}, plan))

      _other ->
        false
    end
  end

  defp object_deletion_succeeds?(root, paths) do
    case ObjectDeletion.prepare(paths, 10_000) do
      {:ok, plan} -> match?({:ok, _, _}, ObjectDeletion.delete(root, plan))
      :fallback -> false
    end
  end

  defp probe_deleted(root, paths, path) do
    with {:ok, updated, _} <- Path.delete(root, {:array, paths}), do: probe(updated, path)
  end

  # Distinguish an absent field from a field whose value is null.
  defp probe(value, []), do: {:present, value}

  defp probe(%Object{fields: fields}, [key | rest]) when is_map(fields) do
    case Map.fetch(fields, key) do
      {:ok, value} -> probe(value, rest)
      :error -> :missing
    end
  end

  defp probe(_value, _path), do: :missing

  defp planned_relation(:remove, _path), do: :remove

  defp planned_relation(plan, [key | rest]) when is_map(plan) do
    case Map.fetch(plan, key) do
      {:ok, child} -> planned_relation(child, rest)
      :error -> :keep
    end
  end

  defp planned_relation(plan, []) when map_size(plan) > 0, do: :descendant
  defp planned_relation(_plan, _path), do: :keep

  # Ancestors of a removal are affected too, even though they keep their own keys.
  defp relation(paths, observed), do: relation(paths, observed, :keep)

  defp relation([], _observed, prior), do: prior

  defp relation([path | rest], observed, prior) do
    case ObjectDeletion.normalize_path(path, 10_000) do
      {:ok, path} ->
        status = path_relation(path, observed)
        relation(rest, observed, combine_relation(prior, status))

      :fallback ->
        :invalid
    end
  end

  defp path_relation(path, observed) do
    case {prefix?(path, observed), prefix?(observed, path)} do
      {true, _} -> :remove
      {false, true} -> :descendant
      {false, false} -> :keep
    end
  end

  defp combine_relation(prior, :keep), do: prior
  defp combine_relation(:remove, _status), do: :remove
  defp combine_relation(_prior, status), do: status

  defp prefix?([], _path), do: true
  defp prefix?([key | prefix], [other | path]), do: key === other and prefix?(prefix, path)
  defp prefix?(_prefix, _path), do: false
end
