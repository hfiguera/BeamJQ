defmodule BeamJQ.PathLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Object, Path, RuntimeError}

  laws "object paths" do
    postlude("path_laws")

    # These callees are reachable from array and string paths or plain Elixir maps.
    # A cutoff raises in Lean, so the laws must reach their results without one.
    cutoff(&Path.index/1)
    cutoff(&Path.array_indexes/4)
    cutoff(&Path.slice_range/2)
    cutoff(&Path.write_index/2)
    cutoff(&Enum.reduce/3)
    cutoff(&Enum.at/2)
    cutoff(&Enum.slice/3)
    cutoff(&Enum.split/2)
    cutoff(&Enum.drop/2)
    cutoff(&List.to_string/1)
    cutoff(&List.duplicate/2)
    cutoff(&List.replace_at/3)
    cutoff(&String.to_charlist/1)
    cutoff(&RuntimeError.invalid_index/2)
    cutoff(&RuntimeError.invalid_path_update/2)

    termination_suffix(&Path.access/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Path.put/3, ~LEAN"partial_fixpoint")
    termination_suffix(&Path.walk/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Path.replace/3, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.object_path?/2, ~LEAN"partial_fixpoint")

    law(reads_back(root, path, value),
      requires: object_path?(root, path) and within_path_limit?(path),
      expects: read_back(root, path, value) === {:ok, value},
      proof: ~LEAN"""
      exact read_back_law root path value requires
      """
    )

    law(preserves_sibling(root, common_path, key, rest, sibling, value),
      requires:
        is_binary(sibling) and sibling !== key and
          valid_sibling_paths?(root, common_path ++ [key | rest], common_path ++ [sibling]),
      expects:
        preserves_field?(root, common_path ++ [key | rest], common_path ++ [sibling], value),
      proof: ~LEAN"""
      exact preserves_sibling_law root common_path key rest sibling value requires
      """
    )
  end

  # A missing field reads as null and setpath can create objects along that branch.
  defp object_path?(_root, []), do: true

  defp object_path?(root, [key | rest]) do
    is_binary(key) and
      case root do
        nil ->
          object_path?(nil, rest)

        %Object{fields: fields, reverse_keys: _keys} when is_map(fields) ->
          not is_map_key(fields, :__struct__) and object_path?(Map.get(fields, key), rest)

        _other ->
          false
      end
  end

  defp object_path?(_root, _path), do: false

  defp within_path_limit?(path), do: length(path) <= 10_000

  defp read_back(root, path, value) do
    with {:ok, updated} <- Path.set(root, {:array, path}, value),
         do: Path.get(updated, {:array, path})
  end

  defp valid_sibling_paths?(root, write_path, sibling_path) do
    object_path?(root, write_path) and within_path_limit?(write_path) and
      within_path_limit?(sibling_path)
  end

  defp preserves_field?(root, write_path, sibling_path, value) do
    with {:ok, original} <- Path.get(root, {:array, sibling_path}),
         {:ok, updated} <- Path.set(root, {:array, write_path}, value),
         {:ok, preserved} <- Path.get(updated, {:array, sibling_path}) do
      original === preserved
    end
  end
end
