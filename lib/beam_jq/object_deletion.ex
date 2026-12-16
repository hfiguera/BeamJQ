defmodule BeamJQ.ObjectDeletion do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  alias BeamJQ.Object

  # Each map groups requests by their first key. A removal takes precedence
  # over requests for descendants, regardless of the input order.
  def prepare(paths, max_depth), do: prepare(paths, %{}, max_depth)

  defp prepare([], plan, _max_depth), do: {:ok, plan}

  defp prepare([path | rest], plan, max_depth) do
    case normalize_path(path, max_depth) do
      {:ok, path} -> prepare(rest, insert(plan, path), max_depth)
      :fallback -> :fallback
    end
  end

  defp prepare(_paths, _plan, _max_depth), do: :fallback

  def normalize_path({:array, items}, max_depth), do: normalize_path(items, max_depth)

  def normalize_path(path, max_depth) when is_list(path) and length(path) <= max_depth,
    do: normalize_keys(path)

  def normalize_path(_path, _max_depth), do: :fallback

  defp normalize_keys([]), do: {:ok, []}

  defp normalize_keys([key | rest]) do
    case selector(key) do
      :fallback ->
        :fallback

      key ->
        case normalize_keys(rest) do
          {:ok, rest} -> {:ok, [key | rest]}
          :fallback -> :fallback
        end
    end
  end

  defp insert(_plan, []), do: :remove
  defp insert(:remove, [_key | _rest]), do: :remove

  defp insert(%{} = plan, [key | rest]) do
    Map.put(plan, key, insert(Map.get(plan, key, %{}), rest))
  end

  defp selector(key) when is_binary(key), do: key
  defp selector({:number, index}), do: integer_selector(index)

  defp selector({:decimal, digits, _, _, index})
       when is_binary(digits) and byte_size(digits) <= 17,
       do: integer_selector(index)

  defp selector(index), do: integer_selector(index)

  defp integer_selector(index) when is_integer(index) and index in -2_147_483_648..2_147_483_647,
    do: index

  defp integer_selector(_index), do: :fallback

  def delete(_value, :remove), do: {:ok, nil, true}
  def delete(value, plan) when map_size(plan) == 0, do: {:ok, value, false}
  def delete(nil, _plan), do: {:ok, nil, false}

  def delete(%Object{fields: %{} = fields, reverse_keys: keys} = object, plan) do
    changes = Map.to_list(plan)

    case delete_fields(fields, changes, false) do
      {:ok, _fields, false} ->
        {:ok, object, false}

      {:ok, fields, true} ->
        {:ok, %Object{fields: fields, reverse_keys: retained_order(keys, plan, changes)}, true}

      :fallback ->
        :fallback
    end
  end

  def delete({:array, items} = array, plan), do: delete_array(array, items, plan)
  def delete(items, plan) when is_list(items), do: delete_array(items, items, plan)

  def delete(_value, _plan), do: :fallback

  defp delete_fields(fields, [], changed?), do: {:ok, fields, changed?}

  defp delete_fields(fields, [{key, plan} | rest], changed?) when is_binary(key) do
    case {plan === :remove, Map.get(fields, key)} do
      {true, _child} ->
        delete_fields(Map.delete(fields, key), rest, true)

      {false, nil} ->
        delete_fields(fields, rest, changed?)

      {false, child} ->
        case delete(child, plan) do
          {:ok, updated, _child_changed?} ->
            delete_fields(Map.put(fields, key, updated), rest, true)

          :fallback ->
            :fallback
        end
    end
  end

  defp delete_fields(_fields, _changes, _changed?), do: :fallback

  defp delete_array(original, items, plan) do
    changes = Map.to_list(plan)

    if integer_edits?(changes) do
      finish_array(original, changes, delete_items(items, plan, 0, -length(items)))
    else
      :fallback
    end
  end

  defp finish_array(_original, _changes, {:ok, items, true}), do: {:ok, {:array, items}, true}

  defp finish_array(original, changes, {:ok, items, false}) do
    if removes_key?(changes), do: {:ok, {:array, items}, true}, else: {:ok, original, false}
  end

  defp finish_array(_original, _changes, :fallback), do: :fallback

  defp integer_edits?([]), do: true
  defp integer_edits?([{index, _edit} | rest]) when is_integer(index), do: integer_edits?(rest)
  defp integer_edits?(_changes), do: false

  # Both counters advance through the original list, including deleted slots.
  # jq processes distinct selectors that alias the same slot in separate
  # groups, which can affect nested deletions. Leave those batches to jq's
  # sort-and-group algorithm.
  defverified slot_edit(plan, position, from_end) do
    case {Map.get(plan, position), Map.get(plan, from_end)} do
      {nil, edit} -> edit
      {edit, nil} -> edit
      {_positive, _negative} -> :fallback
    end
  end

  defp delete_items([], _plan, _position, _from_end), do: {:ok, [], false}

  defp delete_items([item | rest], plan, position, from_end) do
    case slot_edit(plan, position, from_end) do
      :fallback ->
        :fallback

      :remove ->
        case delete_items(rest, plan, position + 1, from_end + 1) do
          {:ok, items, _changed?} -> {:ok, items, true}
          :fallback -> :fallback
        end

      edit ->
        case delete_item(item, edit) do
          {:ok, updated, changed?} ->
            finish_item(updated, changed?, delete_items(rest, plan, position + 1, from_end + 1))

          :fallback ->
            :fallback
        end
    end
  end

  defp delete_item(item, nil), do: {:ok, item, false}
  defp delete_item(nil, _edit), do: {:ok, nil, false}

  defp delete_item(item, edit) do
    case delete(item, edit) do
      {:ok, child, _changed?} -> {:ok, child, true}
      :fallback -> :fallback
    end
  end

  defp finish_item(value, true, {:ok, rest, _changed?}), do: {:ok, [value | rest], true}

  defp finish_item(value, false, {:ok, rest, changed?}), do: {:ok, [value | rest], changed?}

  defp finish_item(_value, _changed?, :fallback), do: :fallback

  defp retained_order(keys, plan, changes) do
    if removes_key?(changes), do: keep_keys(keys, plan), else: keys
  end

  defp removes_key?([{_key, :remove} | _rest]), do: true
  defp removes_key?([_edit | rest]), do: removes_key?(rest)
  defp removes_key?([]), do: false

  defp keep_keys([], _plan), do: []

  defp keep_keys([key | rest], plan) do
    case Map.get(plan, key) do
      :remove -> keep_keys(rest, plan)
      _other -> [key | keep_keys(rest, plan)]
    end
  end
end
