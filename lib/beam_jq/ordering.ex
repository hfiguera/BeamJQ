defmodule BeamJQ.Ordering do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  alias BeamJQ.{Comparison, Object, Path, RuntimeError}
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
      when is_list(items) and is_binary(field),
      do: project_field(mode, items, field)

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

  # Extrema consume parallel lists. Sorting and grouping need key/item
  # pairs, so build each representation directly during the field read.
  defp project_field(mode, items, field) when mode in @extrema do
    with {:ok, keys} <- field_keys(items, field, []) do
      projected_order(mode, items, keys)
    end
  end

  defp project_field(mode, items, field) do
    case field_entries(items, field, [], :direct) do
      {:direct, entries} ->
        direct_entries(mode, entries)

      {:scalar, entries} ->
        direct_entries(mode, Enum.map(entries, &scalar_entry/1))

      {:general, entries} ->
        sort_entries(mode, Enum.map(entries, fn {key, item} -> {{:array, [key]}, item} end))

      {:error, _} = error ->
        error
    end
  end

  # Read the whole projection before comparing keys. A later field error
  # takes precedence over a comparison error among earlier keys.
  defp field_entries([], _, entries, kind), do: {kind, :lists.reverse(entries)}

  defp field_entries([item | rest], field, entries, kind) when is_map(item) do
    key = Map.get(Object.fields(item), field)
    field_entries(rest, field, [{key, item} | entries], key_kind(key, kind))
  end

  defp field_entries([nil | rest], field, entries, kind),
    do: field_entries(rest, field, [{nil, nil} | entries], key_kind(nil, kind))

  defp field_entries([item | _], field, _, _), do: Path.access(item, field)

  # Classification can only widen as more keys arrive. Once a key needs
  # jq comparison, a later null or boolean cannot restore direct sorting.
  defp key_kind(key, kind) do
    cond do
      direct_key?(key) -> kind
      kind != :general and key in [nil, false, true] -> :scalar
      true -> :general
    end
  end

  # BEAM orders numbers before tuples before binaries. Reserve the three
  # numeric tags for jq's null and booleans, lifting integers into tuples.
  defp scalar_entry({nil, item}), do: {0, item}
  defp scalar_entry({false, item}), do: {1, item}
  defp scalar_entry({true, item}), do: {2, item}
  defp scalar_entry({key, item}) when is_integer(key), do: {{key}, item}
  defp scalar_entry(entry), do: entry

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
  @compile {:inline, direct_key?: 1}
  defverified direct_key?(key), do: is_integer(key) or is_binary(key)

  defp direct_order(mode, items, keys) when mode in @extrema, do: extremum(mode, items, keys)

  defp direct_order(mode, items, keys), do: direct_entries(mode, :lists.zip(keys, items))

  defp direct_entries(:unique, entries),
    do: {:ok, {:array, sorted_values(:lists.ukeysort(1, entries))}}

  defp direct_entries(:sort, entries),
    do: {:ok, {:array, sorted_values(:lists.keysort(1, entries))}}

  defp direct_entries(:group, entries),
    do: {:ok, {:array, OrderRuns.collect(:group, :lists.keysort(1, entries), &Kernel.===/2)}}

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

  defverified sorted_values([]), do: []
  defverified sorted_values([{_key, value} | rest]), do: [value | sorted_values(rest)]

  defp same_key?(key, other) do
    case Comparison.equal_bounded(key, other) do
      :too_deep -> throw(:equality_too_deep)
      equal? -> equal?
    end
  end
end
