defmodule BeamJQ.Ordering do
  @moduledoc false

  alias BeamJQ.{Comparison, RuntimeError}

  def order(mode, {:array, items}), do: order(mode, items)

  def order(mode, items) when is_list(items) do
    sort_entries(mode, Enum.map(items, &{&1, &1}))
  end

  def order(_mode, value), do: {:error, RuntimeError.invalid_order(value)}

  def order_by(mode, {:array, items}, keys), do: order_by(mode, items, keys)

  def order_by(mode, items, {:array, keys}) when is_list(items) do
    sort_entries(mode, Enum.zip(keys, items))
  end

  def order_by(_mode, value, keys), do: {:error, RuntimeError.invalid_order(value, keys)}

  defp sort_entries(mode, entries) do
    sorted = Enum.sort(entries, &in_order?/2)
    {:ok, {:array, collect(mode, sorted)}}
  catch
    :comparison_too_deep -> {:error, %RuntimeError{message: "Comparison too deep"}}
    :equality_too_deep -> {:error, %RuntimeError{message: "Equality check too deep"}}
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
