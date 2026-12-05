defmodule BeamJQ.Comparison do
  @moduledoc false

  import BeamJQ.Number, only: [is_numeric: 1]
  alias BeamJQ.{Number, Object}

  @max_depth 10_000

  def compare(left, right), do: compare(left, right, 0, :unbounded)
  def compare_bounded(left, right), do: compare(left, right, 0, :ordering)

  def equal_bounded(left, right) do
    case compare(left, right, 0, :equality) do
      :too_deep -> :too_deep
      result -> result == :eq
    end
  end

  defp compare(_left, _right, depth, mode) when mode != :unbounded and depth > @max_depth,
    do: :too_deep

  defp compare(left, right, depth, mode) do
    left_rank = rank(left)
    right_rank = rank(right)

    if left_rank == right_rank,
      do: same_type(left_rank, left, right, depth, mode),
      else: order(left_rank, right_rank)
  end

  # jq compares different JSON types before looking at their values.
  defp rank(nil), do: 0
  defp rank(false), do: 1
  defp rank(true), do: 2
  defp rank(value) when is_numeric(value), do: 3
  defp rank(value) when is_binary(value), do: 4
  defp rank(value) when is_list(value), do: 5
  defp rank({:array, _items}), do: 5
  defp rank(value) when is_map(value), do: 6

  defp same_type(3, left, right, _depth, _limit), do: Number.compare(left, right)
  defp same_type(4, left, right, _depth, _limit), do: order(left, right)

  defp same_type(5, left, right, depth, mode) do
    if shared_container?(left, right, mode) do
      :eq
    else
      compare_arrays(items(left), items(right), depth + 1, mode)
    end
  end

  defp same_type(6, left, right, depth, mode) do
    if shared_container?(left, right, mode) do
      :eq
    else
      compare_objects(Object.fields(left), Object.fields(right), depth + 1, mode)
    end
  end

  defp same_type(_rank, _left, _right, _depth, _mode), do: :eq

  # jq accepts the same allocated container as equal even if it contains NaN.
  defp shared_container?(left, right, :equality), do: :erts_debug.same(left, right)
  defp shared_container?(_left, _right, _mode), do: false

  defp compare_objects(left, right, depth, mode) do
    left_keys = left |> Map.keys() |> Enum.sort()
    right_keys = right |> Map.keys() |> Enum.sort()

    compare_object_members(left_keys, right_keys, left, right, depth, mode)
  end

  defp compare_object_members(left_keys, right_keys, left, right, depth, mode) do
    case compare_object_keys(left_keys, right_keys, depth, mode) do
      :eq -> compare_fields(left_keys, left, right, depth, mode)
      order -> order
    end
  end

  defp compare_object_keys(left, right, _depth, :equality), do: order(left, right)
  defp compare_object_keys(left, right, depth, mode), do: compare(left, right, depth, mode)

  defp items({:array, items}), do: items
  defp items(items), do: items

  defp compare_arrays([], [], _depth, _limit), do: :eq
  defp compare_arrays([], _right, _depth, _limit), do: :lt
  defp compare_arrays(_left, [], _depth, _limit), do: :gt

  defp compare_arrays([left | left_rest], [right | right_rest], depth, limit) do
    case compare(left, right, depth, limit) do
      :eq -> compare_arrays(left_rest, right_rest, depth, limit)
      order -> order
    end
  end

  defp compare_fields([], _left, _right, _depth, _mode), do: :eq

  defp compare_fields([key | rest], left, right, depth, mode) do
    case compare(Map.fetch!(left, key), Map.fetch!(right, key), depth, mode) do
      :eq -> compare_fields(rest, left, right, depth, mode)
      order -> order
    end
  end

  defp order(value, value), do: :eq
  defp order(left, right) when left < right, do: :lt
  defp order(_left, _right), do: :gt
end
