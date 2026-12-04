defmodule BeamJQ.Path do
  @moduledoc false

  import BeamJQ.Number, only: [is_numeric: 1]
  alias BeamJQ.{Number, Object, RuntimeError}

  @min_index -2_147_483_648
  @max_index 2_147_483_647
  @max_array_index 536_870_911

  def access(nil, key) when is_binary(key) or is_numeric(key), do: {:ok, nil}
  def access(nil, {:slice, _, _}), do: {:ok, nil}
  def access(%Object{fields: fields}, key) when is_binary(key), do: access(fields, key)
  def access(map, key) when is_map(map) and is_binary(key), do: {:ok, Map.get(map, key)}
  def access({:array, items}, key), do: access(items, key)

  def access(items, key) when is_list(items) and is_numeric(key) do
    case index(key) do
      :nan -> {:ok, nil}
      index -> {:ok, Enum.at(items, index)}
    end
  end

  def access(items, {:slice, first, last}) when is_list(items) do
    {start, count} = slice_range(items, first, last)
    {:ok, {:array, Enum.slice(items, start, count)}}
  end

  def access(string, {:slice, first, last}) when is_binary(string) do
    codepoints = String.to_charlist(string)
    {start, count} = slice_range(codepoints, first, last)
    {:ok, codepoints |> Enum.slice(start, count) |> List.to_string()}
  end

  def access(value, key), do: {:error, RuntimeError.invalid_index(value, key)}

  def get(value, []), do: {:ok, value}

  def get(value, [key | rest]) do
    with {:ok, child} <- access(value, key), do: get(child, rest)
  end

  def set(_root, [], value), do: {:ok, value}

  def set(root, [key | rest], value) do
    with {:ok, child} <- access(root, key),
         :ok <- check_array_write(root, key),
         {:ok, child} <- set(child, rest, value) do
      put(root, key, child)
    end
  end

  def delete(root, []), do: {:ok, root}
  def delete(nil, _paths), do: {:ok, nil}

  def delete(root, paths) do
    if [] in paths do
      {:ok, nil}
    else
      groups =
        paths |> Enum.group_by(&hd/1, &tl/1) |> Enum.sort_by(fn {key, _} -> key_order(key) end)

      {direct, descendants} = Enum.split_with(groups, fn {_, children} -> [] in children end)

      with {:ok, root} <- delete_descendants(root, descendants) do
        delete_keys(root, Enum.map(direct, &elem(&1, 0)))
      end
    end
  end

  defp delete_descendants(root, groups) do
    Enum.reduce_while(groups, {:ok, root}, fn {key, children}, {:ok, root} ->
      case delete_child(root, key, children) do
        {:ok, root} -> {:cont, {:ok, root}}
        {:error, _} = error -> {:halt, error}
      end
    end)
  end

  defp delete_child(root, key, children) do
    with {:ok, child} when not is_nil(child) <- access(root, key),
         {:ok, child} <- delete(child, children) do
      put(root, key, child)
    else
      {:ok, nil} -> {:ok, root}
      error -> error
    end
  end

  defp put(root, key, value) when (is_map(root) or is_nil(root)) and is_binary(key) do
    {:ok, Object.put(Object.from_map(root || %{}), key, value)}
  end

  defp put({:array, items}, key, value), do: put(items, key, value)
  defp put(nil, key, value) when is_numeric(key) or is_tuple(key), do: put([], key, value)

  defp put(items, key, value) when is_list(items) and is_numeric(key) do
    size = length(items)

    with {:ok, position} <- write_index(key, size) do
      if position < size do
        {:ok, {:array, List.replace_at(items, position, value)}}
      else
        {:ok, {:array, items ++ List.duplicate(nil, position - size) ++ [value]}}
      end
    end
  end

  defp put(items, {:slice, first, last}, value) when is_list(items) do
    case value do
      {:array, insert} -> splice(items, first, last, insert)
      insert when is_list(insert) -> splice(items, first, last, insert)
      _ -> error("A slice of an array can only be assigned another array")
    end
  end

  defp put(string, {:slice, _, _}, _value) when is_binary(string),
    do: error("Cannot update string slices")

  defp put(value, key, _replacement), do: {:error, RuntimeError.invalid_path_update(value, key)}

  defp splice(items, first, last, insert) do
    {start, count} = slice_range(items, first, last)
    {before, rest} = Enum.split(items, start)
    {:ok, {:array, before ++ insert ++ Enum.drop(rest, count)}}
  end

  defp check_array_write({:array, items}, key), do: check_array_write(items, key)

  defp check_array_write(value, key) when (is_list(value) or is_nil(value)) and is_numeric(key) do
    with {:ok, _} <- write_index(key, length(value || [])), do: :ok
  end

  defp check_array_write(_value, _key), do: :ok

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
  defp delete_keys({:array, items}, keys), do: delete_keys(items, keys)

  defp delete_keys(map, keys) when is_map(map) do
    case Enum.find(keys, &(not is_binary(&1))) do
      nil -> {:ok, Object.drop(Object.from_map(map), keys)}
      invalid -> {:error, RuntimeError.invalid_path_delete(map, invalid)}
    end
  end

  defp delete_keys(items, keys) when is_list(items) do
    size = length(items)

    with {:ok, positions} <- deleted_positions(keys, items, size) do
      remaining =
        for {item, index} <- Enum.with_index(items),
            not MapSet.member?(positions, index),
            do: item

      {:ok, {:array, remaining}}
    end
  end

  defp delete_keys(value, [key | _]), do: {:error, RuntimeError.invalid_path_delete(value, key)}

  defp deleted_positions(keys, items, size) do
    Enum.reduce_while(keys, {:ok, MapSet.new()}, fn key, {:ok, positions} ->
      case key do
        {:slice, first, last} ->
          {start, count} = slice_range(items, first, last)
          {:cont, {:ok, Enum.into(Range.new(start, start + count - 1, 1), positions)}}

        key when is_numeric(key) ->
          {:cont, {:ok, delete_index(positions, Number.double(key), size)}}

        invalid ->
          {:halt, {:error, RuntimeError.invalid_path_delete(items, invalid)}}
      end
    end)
  end

  defp delete_index(positions, number, size) when is_number(number) do
    index = if number < 0, do: size + trunc(number), else: trunc(number)
    MapSet.put(positions, index)
  end

  defp delete_index(positions, _number, _size), do: positions

  defp index(key) do
    case Number.double(key) do
      :nan -> :nan
      :negative_infinity -> @min_index
      :positive_infinity -> @max_index
      number -> number |> trunc() |> max(@min_index) |> min(@max_index)
    end
  end

  defp normalize_index(index, size) when index < 0, do: size + index
  defp normalize_index(index, _size), do: index

  defp slice_range(items, first, last) do
    size = length(items)
    start = slice_bound(first, size, 0)
    stop = slice_bound(last, size, size)
    {start, max(stop - start, 0)}
  end

  defp slice_bound(nil, _size, default), do: default

  defp slice_bound(index, size, _default),
    do: index |> normalize_index(size) |> max(0) |> min(size)

  defp key_order(key) when is_numeric(key), do: {0, index(key)}
  defp key_order(key) when is_binary(key), do: {1, key}
  defp key_order({:slice, first, last}), do: {2, {bound_order(last), bound_order(first)}}

  defp bound_order(nil), do: {0, 0}
  defp bound_order(index), do: {1, index}

  defp error(message), do: {:error, %RuntimeError{message: message}}
end
