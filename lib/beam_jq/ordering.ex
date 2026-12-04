defmodule BeamJQ.Ordering do
  @moduledoc false

  alias BeamJQ.{Comparison, RuntimeError}

  @extrema [:min, :max]

  def order(mode, {:array, items}), do: order(mode, items)

  def order(mode, items) when is_list(items) and mode in @extrema,
    do: extremum(mode, items, items)

  def order(mode, items) when is_list(items) do
    sort_entries(mode, Enum.map(items, &{&1, &1}))
  end

  def order(mode, value) when mode in @extrema,
    do: {:error, RuntimeError.invalid_extremum(value, value)}

  def order(_mode, value), do: {:error, RuntimeError.invalid_order(value)}

  def order_by(mode, {:array, items}, keys), do: order_by(mode, items, keys)

  def order_by(mode, items, {:array, keys}) when is_list(items) and mode in @extrema,
    do: extremum(mode, items, keys)

  def order_by(mode, items, {:array, keys}) when is_list(items) do
    sort_entries(mode, Enum.zip(keys, items))
  end

  def order_by(mode, value, keys) when mode in @extrema,
    do: {:error, RuntimeError.invalid_extremum(value, keys)}

  def order_by(_mode, value, keys), do: {:error, RuntimeError.invalid_order(value, keys)}

  def search({:array, items}, target), do: search(items, target)

  def search(items, target) when is_list(items) do
    items = List.to_tuple(items)
    search(items, target, 0, tuple_size(items))
  end

  def search(value, _target),
    do: {:error, RuntimeError.invalid_type(value, "cannot be searched from")}

  defp search(_items, _target, start, start), do: {:ok, {:number, -1 - start}}

  defp search(items, target, start, stop) do
    middle = div(start + stop, 2)

    case Comparison.compare_bounded(target, elem(items, middle)) do
      :eq -> {:ok, {:number, middle}}
      :lt -> search(items, target, start, middle)
      :gt -> search(items, target, middle + 1, stop)
      :too_deep -> {:error, RuntimeError.comparison_too_deep()}
    end
  end

  defp extremum(_mode, [], []), do: {:ok, nil}

  defp extremum(mode, [first | items], [key | keys]),
    do: extremum(mode, items, keys, {key, first})

  defp extremum(_mode, [], [], {_key, value}), do: {:ok, value}

  defp extremum(mode, [value | items], [key | keys], {best_key, _} = best) do
    case Comparison.compare_bounded(key, best_key) do
      :too_deep ->
        {:error, RuntimeError.comparison_too_deep()}

      comparison ->
        selected = if preferable?(mode, comparison), do: {key, value}, else: best
        extremum(mode, items, keys, selected)
    end
  end

  # jq keeps the first minimum and the last maximum on ties.
  defp preferable?(:min, comparison), do: comparison == :lt
  defp preferable?(:max, comparison), do: comparison != :lt

  defp sort_entries(mode, entries) do
    sorted = Enum.sort(entries, &in_order?/2)
    {:ok, {:array, collect(mode, sorted)}}
  catch
    :comparison_too_deep -> {:error, RuntimeError.comparison_too_deep()}
    :equality_too_deep -> {:error, RuntimeError.equality_too_deep()}
  end

  # Enum.sort/2 preserves the original order for equal keys with this comparator.
  defp in_order?({left, _}, {right, _}) do
    case Comparison.compare_bounded(left, right) do
      :too_deep -> throw(:comparison_too_deep)
      order -> order != :gt
    end
  end

  defp collect(:sort, entries), do: Enum.map(entries, &elem(&1, 1))
  defp collect(:unique, entries), do: unique(entries, [])
  defp collect(:group, entries), do: groups(entries, [])

  defp unique([], values), do: Enum.reverse(values)

  defp unique([{key, value} | entries], values) do
    remaining = Enum.drop_while(entries, &same_key?(key, &1))
    unique(remaining, [value | values])
  end

  defp groups([], groups), do: Enum.reverse(groups)

  defp groups([{key, first} | entries], groups) do
    {matching, remaining} = Enum.split_while(entries, &same_key?(key, &1))
    group = {:array, [first | Enum.map(matching, &elem(&1, 1))]}
    groups(remaining, [group | groups])
  end

  defp same_key?(key, {other, _}) do
    case Comparison.equal_bounded(key, other) do
      :too_deep -> throw(:equality_too_deep)
      equal? -> equal?
    end
  end
end
