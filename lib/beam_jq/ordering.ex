defmodule BeamJQ.Ordering do
  @moduledoc false

  alias BeamJQ.{Comparison, Path, RuntimeError}
  alias BeamJQ.Evaluator.{ArraySearch, Extrema, OrderRuns}

  @extrema [:min, :max]

  def order(mode, {:array, items}), do: order(mode, items)

  def order(mode, items) when is_list(items) and mode in @extrema,
    do: extremum(mode, items, items)

  def order(mode, items) when is_list(items) do
    if mode in [:sort, :unique] and direct_keys?(items) do
      sorted = if mode == :sort, do: :lists.sort(items), else: :lists.usort(items)
      {:ok, {:array, sorted}}
    else
      sort_entries(mode, Enum.map(items, &{&1, &1}))
    end
  end

  def order(mode, value) when mode in @extrema,
    do: {:error, RuntimeError.invalid_extremum(value, value)}

  def order(_mode, value), do: {:error, RuntimeError.invalid_order(value)}

  # Identity and static field reads produce one key without consuming input
  # or invoking user code. Other selectors keep the ordinary key collector.
  def project(mode, {:array, items}, keys), do: project(mode, items, keys)

  def project(mode, items, {:array, {:pipe, :iterate, {:array, :identity}}}) when is_list(items),
    do: projected_order(mode, items, items)

  def project(mode, items, {:array, {:pipe, :iterate, {:array, {:access, field}}}})
      when is_list(items) and is_binary(field) do
    with {:ok, keys} <- field_keys(items, field, []) do
      projected_order(mode, items, keys)
    end
  end

  def project(_mode, _current, _keys), do: :fallback

  def order_by(mode, {:array, items}, keys), do: order_by(mode, items, keys)

  def order_by(mode, items, {:array, keys}) when is_list(items) and mode in @extrema,
    do: extremum(mode, items, keys)

  def order_by(mode, items, {:array, keys}) when is_list(items) do
    sort_entries(mode, :lists.zip(keys, items, :trim))
  end

  def order_by(mode, value, keys) when mode in @extrema,
    do: {:error, RuntimeError.invalid_extremum(value, keys)}

  def order_by(_mode, value, keys), do: {:error, RuntimeError.invalid_order(value, keys)}

  def search({:array, items}, target), do: search(items, target)

  def search(items, target) when is_list(items) do
    case ArraySearch.search(List.to_tuple(items), target, &Comparison.compare_bounded/2) do
      :too_deep -> {:error, RuntimeError.comparison_too_deep()}
      {:ok, _index} = found -> found
    end
  end

  def search(value, _target),
    do: {:error, RuntimeError.invalid_type(value, "cannot be searched from")}

  defp extremum(mode, items, keys) do
    case Extrema.select(mode, items, keys, &Comparison.compare_bounded/2) do
      :too_deep -> {:error, RuntimeError.comparison_too_deep()}
      {:ok, _value} = result -> result
    end
  end

  # Read the whole projection before comparing keys. A later field error
  # takes precedence over a comparison error among earlier keys.
  defp field_keys([], _field, keys), do: {:ok, :lists.reverse(keys)}

  defp field_keys([item | rest], field, keys) do
    case Path.access(item, field) do
      {:ok, key} -> field_keys(rest, field, [key | keys])
      {:error, _} = error -> error
    end
  end

  defp projected_order(mode, items, keys) do
    if direct_keys?(keys) do
      direct_order(mode, items, keys)
    else
      # Restore the singleton arrays for the depth budget and jq equality.
      order_by(mode, items, {:array, Enum.map(keys, &{:array, [&1]})})
    end
  end

  # BEAM term order agrees with jq for any mixture of integers and strings.
  # One computed number can change comparisons even between equal-looking keys.
  defp direct_keys?(keys), do: :lists.all(&direct_key?/1, keys)
  defp direct_key?(key), do: is_integer(key) or is_binary(key)

  defp direct_order(mode, items, keys) when mode in @extrema, do: extremum(mode, items, keys)

  defp direct_order(mode, items, keys) do
    entries = :lists.keysort(1, :lists.zip(keys, items))
    {:ok, {:array, collect(mode, entries)}}
  end

  defp sort_entries(mode, entries) do
    sorted = :lists.sort(&in_order?/2, entries)
    {:ok, {:array, collect(mode, sorted)}}
  catch
    :comparison_too_deep -> {:error, RuntimeError.comparison_too_deep()}
    :equality_too_deep -> {:error, RuntimeError.equality_too_deep()}
  end

  # The OTP sorter preserves original order when the comparator treats tied keys as ordered.
  defp in_order?({left, _}, {right, _}) do
    case Comparison.compare_bounded(left, right) do
      :too_deep -> throw(:comparison_too_deep)
      order -> order != :gt
    end
  end

  defp collect(:sort, entries), do: sorted_values(entries)
  defp collect(mode, entries), do: OrderRuns.collect(mode, entries, &same_key?/2)

  defp sorted_values([]), do: []
  defp sorted_values([{_key, value} | rest]), do: [value | sorted_values(rest)]

  defp same_key?(key, other) do
    case Comparison.equal_bounded(key, other) do
      :too_deep -> throw(:equality_too_deep)
      equal? -> equal?
    end
  end
end
