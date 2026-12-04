defmodule BeamJQ.ObjectDeletion do
  @moduledoc false

  alias BeamJQ.Object

  # Each map groups requests by their first key. A removal takes precedence
  # over requests for descendants, regardless of the input order.
  def prepare(paths, max_depth), do: prepare(paths, %{}, max_depth)

  defp prepare([], plan, _max_depth), do: {:ok, plan}

  defp prepare([path | rest], plan, max_depth) do
    case path_items(path) do
      path when is_list(path) and length(path) <= max_depth ->
        case insert(plan, path) do
          {:ok, plan} -> prepare(rest, plan, max_depth)
          :fallback -> :fallback
        end

      _invalid ->
        :fallback
    end
  end

  defp prepare(_paths, _plan, _max_depth), do: :fallback

  defp path_items({:array, items}), do: items
  defp path_items(items), do: items

  defp insert(_plan, []), do: {:ok, :remove}

  defp insert(:remove, [key | rest]) when is_binary(key) do
    insert(:remove, rest)
  end

  defp insert(%{} = plan, [key | rest]) when is_binary(key) do
    case insert(Map.get(plan, key, %{}), rest) do
      {:ok, child} -> {:ok, Map.put(plan, key, child)}
      :fallback -> :fallback
    end
  end

  defp insert(_plan, _path), do: :fallback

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

  def delete(_value, _plan), do: :fallback

  defp delete_fields(fields, [], changed?), do: {:ok, fields, changed?}

  defp delete_fields(fields, [{key, plan} | rest], changed?) do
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
