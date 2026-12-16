defmodule BeamJQ.Path do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  import BeamJQ.Number, only: [is_numeric: 1]

  alias BeamJQ.{
    ArrayDeletion,
    Comparison,
    Number,
    Object,
    ObjectDeletion,
    PathOrder,
    RuntimeError,
    Value
  }

  alias BeamJQ.Evaluator.Matching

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
    with {:ok, start, stop} <- slice_range(length(items), key) do
      {:ok, {:array, ArrayDeletion.slice(items, start, stop)}}
    end
  end

  def access(string, key) when is_binary(string) and is_map(key), do: string_slice(string, key)

  def access(value, key), do: {:error, RuntimeError.invalid_index(value, key)}

  # Every integer in the index range is exactly representable as binary64.
  def index(key) when is_integer(key) and key in @min_index..@max_index, do: key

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

  # A single binary key needs no depth or array-position check. Read before
  # projecting so a container error wins over any error in the update.
  def update_field(root, key, project) when is_binary(key) do
    with {:ok, current} <- access(root, key),
         {:ok, value} <- project.(current) do
      put(root, key, value)
    end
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

  def same_deletion_group?(left, right) when is_integer(left) and is_integer(right),
    do: left === right

  def same_deletion_group?(left, right), do: Comparison.compare(left, right) == :eq

  def delete_mixed(root, paths) do
    delete_sorted(root, PathOrder.sort(paths))
  end

  def delete_sorted(root, paths) do
    with {:ok, paths} <- validate_paths(paths, []), do: traverse_deletion(root, paths)
  end

  defverified validate_path(path) when is_array(path), do: validate_depth(items(path))
  defverified validate_path(_path), do: error("Path must be specified as an array")

  defverified validate_depth(path) when length(path) <= @max_depth, do: {:ok, path}
  defverified validate_depth(_path), do: error("Path too deep")

  defp validate_paths([], validated), do: {:ok, :lists.reverse(validated, [])}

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

  # Paths are validated and sorted once before descending into their groups.
  defp traverse_deletion(root, []), do: {:ok, root, false}
  defp traverse_deletion(_root, [[] | _]), do: {:ok, nil, true}
  defp traverse_deletion(root, paths), do: delete_groups(root, paths, [], false)

  defp delete_groups(root, [], keys, changed?) do
    with {:ok, value} <- delete_keys(root, :lists.reverse(keys, [])) do
      {:ok, value, changed? or (keys != [] and not is_nil(root))}
    end
  end

  defp delete_groups(root, [[key | path] | pending], keys, changed?) do
    {children, rest} = take_deletion_group(key, pending, [path])

    case path do
      [] ->
        delete_groups(root, rest, [key | keys], changed?)

      _path ->
        with {:ok, root, written?} <- delete_child(root, key, children) do
          delete_groups(root, rest, keys, changed? or written?)
        end
    end
  end

  defp take_deletion_group(key, [[other | path] | rest] = pending, children) do
    if same_deletion_group?(key, other) do
      take_deletion_group(key, rest, [path | children])
    else
      {:lists.reverse(children, []), pending}
    end
  end

  defp take_deletion_group(_key, [], children), do: {:lists.reverse(children, []), []}

  defp delete_child(root, key, children) do
    case access(root, key) do
      {:ok, nil} ->
        {:ok, root, false}

      {:ok, child} ->
        with {:ok, child, _changed?} <- traverse_deletion(child, children),
             {:ok, root} <- put(root, key, child) do
          {:ok, root, true}
        end

      error ->
        error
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
    with {:ok, start, stop} <- slice_range(length(items), key) do
      if is_array(value) do
        {:ok, {:array, ArrayDeletion.splice(items, start, stop, items(value))}}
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

  defverified write_index(key, size) do
    case index(key) do
      :nan ->
        error("Cannot set array element at NaN index")

      index ->
        write_position(normalize_index(index, size))
    end
  end

  def write_position(pos) when pos < 0, do: error("Out of bounds negative array index")
  def write_position(pos) when pos > @max_array_index, do: error("Array index too large")
  def write_position(pos), do: {:ok, pos}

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
    with {:ok, spans} <- deletion_spans(keys, items) do
      {:ok, {:array, ArrayDeletion.discard(items, spans)}}
    end
  end

  defp delete_keys(value, [key | _]), do: {:error, RuntimeError.invalid_path_delete(value, key)}

  defp deletion_spans(keys, items), do: deletion_spans(keys, items, length(items), [])

  defp deletion_spans([], _items, _size, spans), do: {:ok, spans}

  defp deletion_spans([key | rest], items, size, spans) do
    case deletion_span(key, items, size) do
      {:ok, span} -> deletion_spans(rest, items, size, [span | spans])
      :skip -> deletion_spans(rest, items, size, spans)
      {:error, _} = error -> error
    end
  end

  defp deletion_span(key, _items, size) when is_map(key) do
    with {:ok, start, stop} <- slice_range(size, key) do
      {:ok, {start, stop}}
    end
  end

  defp deletion_span(key, _items, size) when is_numeric(key) do
    case Number.double(key) do
      number when number < 0 -> {:ok, ArrayDeletion.index_span(trunc(number), size)}
      number when is_number(number) -> {:ok, ArrayDeletion.index_span(trunc(number), 0)}
      _special -> :skip
    end
  end

  defp deletion_span(key, items, _size),
    do: {:error, RuntimeError.invalid_path_delete(items, key)}

  defp array_at(items, index) when index < 0 do
    position = normalize_index(index, length(items))
    if position < 0, do: nil, else: array_at_position(items, position)
  end

  defp array_at(items, position), do: array_at_position(items, position)

  defp array_at_position([], _position), do: nil
  defp array_at_position([value | _rest], 0), do: value
  defp array_at_position([_value | rest], position), do: array_at_position(rest, position - 1)

  defp normalize_index(index, size), do: ArrayDeletion.position(index, size)

  defp string_slice(string, key) do
    with {:ok, start, stop} <- slice_range(string_size(string), key) do
      {:ok, Value.utf8_slice(string, start, stop)}
    end
  end

  defp string_size(string) do
    Value.utf8_size(string)
  catch
    # Keep String.to_charlist/1's exception for malformed input binaries.
    :error, :function_clause -> length(String.to_charlist(string))
  end

  defverified slice_range(size, key) do
    case Object.fields(key) do
      %{"start" => first, "end" => last} ->
        resolved =
          with {:ok, first} <- slice_bound(first, size, 0),
               {:ok, last} <- slice_bound(last, size, size) do
            {:ok, ArrayDeletion.slice_span(first, last)}
          end

        case resolved do
          {:ok, {start, stop}} -> {:ok, start, stop}
          :invalid -> error("Array/string slice indices must be integers")
        end

      _ ->
        error("Array/string slice indices must be integers")
    end
  end

  defverified slice_bound(nil, _size, default), do: {:ok, default}

  defverified slice_bound(number, size, default) when is_numeric(number) do
    bound =
      case Number.double(number) do
        :nan -> default
        :negative_infinity -> 0
        :positive_infinity -> size
        number -> ArrayDeletion.clip_bound(number, size)
      end

    {:ok, bound}
  end

  defverified slice_bound(_value, _size, _default), do: :invalid

  defp array_indexes(items, pattern, index, matches) do
    case Matching.indices(
           items,
           pattern,
           index,
           matches,
           &Comparison.equal_bounded/2
         ) do
      :too_deep -> {:error, RuntimeError.equality_too_deep()}
      {:ok, _} = result -> result
    end
  end

  defp items({:array, items}), do: items
  defp items(items), do: items

  defp error(message), do: {:error, %RuntimeError{message: message}}
end
