defmodule BeamJQ.Path do
  @moduledoc false

  import BeamJQ.Number, only: [is_numeric: 1]
  alias BeamJQ.{Comparison, Number, Object, ObjectDeletion, RuntimeError}

  @min_index -2_147_483_648
  @max_index 2_147_483_647
  @max_array_index 536_870_911
  @max_depth 10_000

  defguardp is_array(value)
            when is_list(value) or
                   (is_tuple(value) and tuple_size(value) == 2 and elem(value, 0) == :array)

  def slice_key(first, last) do
    %Object{} |> Object.put("start", first) |> Object.put("end", last)
  end

  def access(nil, key) when is_binary(key) or is_map(key) or is_numeric(key), do: {:ok, nil}
  def access({:array, items}, key), do: access(items, key)

  def access(items, key) when is_list(items) and is_numeric(key) do
    case index(key) do
      :nan -> {:ok, nil}
      index -> {:ok, array_at(items, index)}
    end
  end

  def access(%Object{fields: fields}, key) when is_binary(key), do: access(fields, key)
  def access(map, key) when is_map(map) and is_binary(key), do: {:ok, Map.get(map, key)}

  def access(items, key) when is_list(items) and is_array(key) do
    array_indexes(items, items(key), 0, [])
  end

  def access(items, key) when is_list(items) and is_map(key) do
    with {:ok, start, count} <- slice_range(length(items), key) do
      {:ok, {:array, Enum.slice(items, start, count)}}
    end
  end

  def access(string, key) when is_binary(string) and is_map(key) do
    codepoints = String.to_charlist(string)

    with {:ok, start, count} <- slice_range(length(codepoints), key) do
      {:ok, codepoints |> Enum.slice(start, count) |> List.to_string()}
    end
  end

  def access(value, key), do: {:error, RuntimeError.invalid_index(value, key)}

  def index(key) do
    case Number.double(key) do
      :nan -> :nan
      :negative_infinity -> @min_index
      :positive_infinity -> @max_index
      number -> number |> trunc() |> max(@min_index) |> min(@max_index)
    end
  end

  def get(root, path) do
    with {:ok, path} <- validate_path(path), do: walk(root, path)
  end

  def set(root, path, value) do
    with {:ok, path} <- validate_path(path), do: replace(root, path, value)
  end

  def delete(root, paths) when is_array(paths) do
    paths = items(paths)

    case ObjectDeletion.prepare(paths, @max_depth) do
      {:ok, plan} ->
        case ObjectDeletion.delete(root, plan) do
          {:ok, _, _} = deleted -> deleted
          :fallback -> delete_mixed(root, paths)
        end

      :fallback ->
        delete_mixed(root, paths)
    end
  end

  def delete(_root, _paths), do: error("Paths must be specified as an array")

  defp delete_mixed(root, paths) do
    paths = Enum.sort(paths, &(Comparison.compare(&1, &2) != :gt))

    with {:ok, paths} <- validate_paths(paths, []) do
      delete_sorted(root, paths)
    end
  end

  defp validate_path(path) when is_array(path), do: validate_depth(items(path))
  defp validate_path(_path), do: error("Path must be specified as an array")

  defp validate_depth(path) when length(path) <= @max_depth, do: {:ok, path}
  defp validate_depth(_path), do: error("Path too deep")

  defp validate_paths([], validated), do: {:ok, Enum.reverse(validated)}

  defp validate_paths([path | rest], validated) when is_array(path) do
    with {:ok, path} <- validate_depth(items(path)), do: validate_paths(rest, [path | validated])
  end

  defp validate_paths([path | _], _validated),
    do: {:error, RuntimeError.invalid_deletion_path(path)}

  defp walk(value, []), do: {:ok, value}

  defp walk(value, [key | rest]) do
    with {:ok, child} <- access(value, key), do: walk(child, rest)
  end

  defp replace(_root, [], value), do: {:ok, value}

  defp replace(root, [key | rest], value) do
    with {:ok, child} <- access(root, key),
         :ok <- check_write(root, key),
         {:ok, child} <- replace(child, rest, value) do
      put(root, key, child)
    end
  end

  defp delete_sorted(root, []), do: {:ok, root, false}
  defp delete_sorted(_root, [[] | _]), do: {:ok, nil, true}
  defp delete_sorted(root, paths), do: delete_groups(root, paths, [], false)

  defp delete_groups(root, [], keys, changed?) do
    with {:ok, value} <- delete_keys(root, Enum.reverse(keys)) do
      {:ok, value, changed? or (keys != [] and not is_nil(root))}
    end
  end

  defp delete_groups(root, [[key | path] | pending], keys, changed?) do
    {matching, rest} =
      Enum.split_while(pending, fn [other | _] ->
        Comparison.compare(key, other) == :eq
      end)

    case path do
      [] ->
        delete_groups(root, rest, [key | keys], changed?)

      path ->
        with {:ok, root, written?} <- delete_child(root, key, [path | Enum.map(matching, &tl/1)]) do
          delete_groups(root, rest, keys, changed? or written?)
        end
    end
  end

  defp delete_child(root, key, children) do
    with {:ok, child} when not is_nil(child) <- access(root, key),
         {:ok, child, _changed?} <- delete_sorted(child, children),
         {:ok, root} <- put(root, key, child) do
      {:ok, root, true}
    else
      {:ok, nil} -> {:ok, root, false}
      error -> error
    end
  end

  defp put({:array, items}, key, value), do: put(items, key, value)
  defp put(nil, key, value) when is_map(key) or is_numeric(key), do: put([], key, value)

  defp put(root, key, value) when (is_map(root) or is_nil(root)) and is_binary(key) do
    {:ok, Object.put(Object.from_map(root || %{}), key, value)}
  end

  defp put(items, key, value) when is_list(items) and is_numeric(key),
    do: put_index(items, key, value)

  defp put(items, key, value) when is_list(items) and is_map(key) do
    with {:ok, start, count} <- slice_range(length(items), key) do
      if is_array(value) do
        {before, rest} = Enum.split(items, start)
        {:ok, {:array, before ++ items(value) ++ Enum.drop(rest, count)}}
      else
        error("A slice of an array can only be assigned another array")
      end
    end
  end

  defp put(string, key, _value) when is_binary(string) and is_map(key),
    do: error("Cannot update string slices")

  defp put(value, key, _replacement), do: {:error, RuntimeError.invalid_path_update(value, key)}

  defp put_index(items, key, value) do
    size = length(items)

    with {:ok, position} <- write_index(key, size) do
      if position < size do
        {:ok, {:array, List.replace_at(items, position, value)}}
      else
        {:ok, {:array, items ++ List.duplicate(nil, position - size) ++ [value]}}
      end
    end
  end

  defp check_write(value, key) when (is_array(value) or is_nil(value)) and is_numeric(key) do
    with {:ok, _} <- write_index(key, length(items(value || []))), do: :ok
  end

  defp check_write(value, key) when is_array(value) and is_array(key),
    do: {:error, RuntimeError.invalid_path_update(value, key)}

  defp check_write(_value, _key), do: :ok

  defp write_index(key, size) do
    case index(key) do
      :nan ->
        error("Cannot set array element at NaN index")

      index ->
        case normalize_index(index, size) do
          pos when pos < 0 -> error("Out of bounds negative array index")
          pos when pos > @max_array_index -> error("Array index too large")
          pos -> {:ok, pos}
        end
    end
  end

  defp delete_keys(value, []), do: {:ok, value}
  defp delete_keys(nil, _keys), do: {:ok, nil}
  defp delete_keys({:array, items}, keys), do: delete_keys(items, keys)

  defp delete_keys(map, keys) when is_map(map) do
    case Enum.find(keys, :no_invalid_key, &(not is_binary(&1))) do
      :no_invalid_key -> {:ok, Object.drop(Object.from_map(map), keys)}
      invalid -> {:error, RuntimeError.invalid_path_delete(map, invalid)}
    end
  end

  defp delete_keys(items, keys) when is_list(items) do
    with {:ok, positions} <- deleted_positions(keys, items) do
      remaining =
        for {item, index} <- Enum.with_index(items),
            not MapSet.member?(positions, index),
            do: item

      {:ok, {:array, remaining}}
    end
  end

  defp delete_keys(value, [key | _]), do: {:error, RuntimeError.invalid_path_delete(value, key)}

  defp deleted_positions(keys, items) do
    size = length(items)

    Enum.reduce_while(keys, {:ok, MapSet.new()}, fn key, {:ok, positions} ->
      case delete_positions(positions, key, items, size) do
        {:ok, positions} -> {:cont, {:ok, positions}}
        {:error, _} = error -> {:halt, error}
      end
    end)
  end

  defp delete_positions(positions, key, _items, size) when is_map(key) do
    with {:ok, start, count} <- slice_range(size, key) do
      {:ok, Enum.into(Range.new(start, start + count - 1, 1), positions)}
    end
  end

  defp delete_positions(positions, key, _items, size) when is_numeric(key) do
    case Number.double(key) do
      number when number < 0 -> {:ok, MapSet.put(positions, size + trunc(number))}
      number when is_number(number) -> {:ok, MapSet.put(positions, trunc(number))}
      _special -> {:ok, positions}
    end
  end

  defp delete_positions(_positions, key, items, _size),
    do: {:error, RuntimeError.invalid_path_delete(items, key)}

  defp array_at(items, index) when index < 0 do
    position = normalize_index(index, length(items))
    if position < 0, do: nil, else: array_at_position(items, position)
  end

  defp array_at(items, position), do: array_at_position(items, position)

  defp array_at_position([], _position), do: nil
  defp array_at_position([value | _rest], 0), do: value
  defp array_at_position([_value | rest], position), do: array_at_position(rest, position - 1)

  defp normalize_index(index, size) when index < 0, do: size + index
  defp normalize_index(index, _size), do: index

  defp slice_range(size, key) do
    with %{"start" => first, "end" => last} <- Object.fields(key),
         {:ok, first} <- slice_bound(first, size, 0),
         {:ok, last} <- slice_bound(last, size, size) do
      start = floor(first)
      {:ok, start, max(ceil(last) - start, 0)}
    else
      _ -> error("Array/string slice indices must be integers")
    end
  end

  defp slice_bound(nil, _size, default), do: {:ok, default}

  defp slice_bound(number, size, default) when is_numeric(number) do
    bound =
      case Number.double(number) do
        :nan -> default
        :negative_infinity -> 0
        :positive_infinity -> size
        number -> number |> normalize_index(size) |> max(0) |> min(size)
      end

    {:ok, bound}
  end

  defp slice_bound(_value, _size, _default), do: :invalid

  defp array_indexes([], _pattern, _index, matches), do: {:ok, {:array, Enum.reverse(matches)}}
  defp array_indexes(_items, [], _index, _matches), do: {:ok, {:array, []}}

  defp array_indexes([_ | rest] = items, pattern, index, matches) do
    case matches_pattern?(items, pattern, true) do
      true -> array_indexes(rest, pattern, index + 1, [index | matches])
      false -> array_indexes(rest, pattern, index + 1, matches)
      :too_deep -> {:error, RuntimeError.equality_too_deep()}
    end
  end

  defp matches_pattern?(_items, [], matched?), do: matched?
  defp matches_pattern?([], [_ | _], _matched?), do: false

  defp matches_pattern?([item | rest], [expected | pattern], matched?) do
    # jq can encounter an equality error after a mismatch in the same window.
    case Comparison.equal_bounded(item, expected) do
      :too_deep -> :too_deep
      equal? -> matches_pattern?(rest, pattern, matched? and equal?)
    end
  end

  defp items({:array, items}), do: items
  defp items(items), do: items

  defp error(message), do: {:error, %RuntimeError{message: message}}
end
