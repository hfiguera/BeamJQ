defmodule BeamJQ.Comparison do
  @moduledoc false

  import BeamJQ.Number, only: [is_numeric: 1]
  alias BeamJQ.{Number, Object}

  def compare(left, right) do
    left_rank = rank(left)
    right_rank = rank(right)

    if left_rank == right_rank,
      do: same_type(left_rank, left, right),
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

  defp same_type(3, left, right), do: Number.compare(left, right)
  defp same_type(4, left, right), do: order(left, right)
  defp same_type(5, left, right), do: compare_arrays(items(left), items(right))

  defp same_type(6, left, right) do
    left = Object.fields(left)
    right = Object.fields(right)
    left_keys = left |> Map.keys() |> Enum.sort()
    right_keys = right |> Map.keys() |> Enum.sort()

    case compare_arrays(left_keys, right_keys) do
      :eq -> compare_fields(left_keys, left, right)
      order -> order
    end
  end

  defp same_type(_rank, _left, _right), do: :eq

  defp items({:array, items}), do: items
  defp items(items), do: items

  defp compare_arrays([], []), do: :eq
  defp compare_arrays([], _right), do: :lt
  defp compare_arrays(_left, []), do: :gt

  defp compare_arrays([left | left_rest], [right | right_rest]) do
    case compare(left, right) do
      :eq -> compare_arrays(left_rest, right_rest)
      order -> order
    end
  end

  defp compare_fields(keys, left, right) do
    Enum.reduce_while(keys, :eq, fn key, :eq ->
      case compare(Map.fetch!(left, key), Map.fetch!(right, key)) do
        :eq -> {:cont, :eq}
        order -> {:halt, order}
      end
    end)
  end

  defp order(value, value), do: :eq
  defp order(left, right) when left < right, do: :lt
  defp order(_left, _right), do: :gt
end
