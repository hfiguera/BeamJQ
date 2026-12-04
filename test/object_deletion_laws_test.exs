defmodule BeamJQ.ObjectDeletionLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Object, ObjectDeletion, Path}

  laws "object and array deletions" do
    postlude("object_deletion_laws")

    # Slices, fractional indices, and aliased index groups use the sorted fallback.
    cutoff(&Path.delete_mixed/2)
    cutoff(&Path.error/1)

    termination_suffix(&ObjectDeletion.prepare/3, ~LEAN"partial_fixpoint")
    termination_suffix(&ObjectDeletion.normalize_path/2, ~LEAN"partial_fixpoint")
    termination_suffix(&ObjectDeletion.normalize_keys/1, ~LEAN"partial_fixpoint")
    termination_suffix(&ObjectDeletion.integer_edits?/1, ~LEAN"partial_fixpoint")
    termination_suffix(&ObjectDeletion.insert/2, ~LEAN"partial_fixpoint")
    termination_suffix(&ObjectDeletion.delete/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&ObjectDeletion.removes_key?/1, ~LEAN"partial_fixpoint")
    termination_suffix(&ObjectDeletion.keep_keys/2, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.probe/2, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.prefix?/2, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.relation/3, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.mixed_probe/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&__MODULE__.at/2, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.remap/3, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&__MODULE__.locate/5, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&__MODULE__.slots_match?/5, ~LEAN"partial_fixpoint")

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
  end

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

    assert {:ok, {:array, [updated_row, updated_tail]}, true} =
             Path.delete({:array, items}, paths)

    assert Object.keys(updated_row) == ["name"]
    assert Object.keys(updated_tail) == []
  end

  test "positive and negative aliases preserve jq's separate nested deletion groups" do
    input = {:array, [{:array, [6, 7, 8]}]}

    assert {:ok, {:array, [{:array, [7]}]}, true} =
             Path.delete(input, [[-1, 0], [0, 1]])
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
