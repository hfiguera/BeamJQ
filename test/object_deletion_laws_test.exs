defmodule BeamJQ.ObjectDeletionLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Object, ObjectDeletion, Path}

  laws "object-only deletions" do
    postlude("object_deletion_laws")

    # Mixed paths use the general deletion implementation.
    cutoff(&Path.delete_mixed/2)
    cutoff(&Path.error/1)

    termination_suffix(&ObjectDeletion.prepare/3, ~LEAN"partial_fixpoint")
    termination_suffix(&ObjectDeletion.insert/2, ~LEAN"partial_fixpoint")
    termination_suffix(&ObjectDeletion.delete/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&ObjectDeletion.removes_key?/1, ~LEAN"partial_fixpoint")
    termination_suffix(&ObjectDeletion.keep_keys/2, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.probe/2, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.prefix?/2, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.relation/3, ~LEAN"partial_fixpoint")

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
    status = path_relation(path_items(path), observed)
    relation(rest, observed, combine_relation(prior, status))
  end

  defp path_items({:array, items}), do: items
  defp path_items(items), do: items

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
