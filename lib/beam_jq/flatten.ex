defmodule BeamJQ.Flatten do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  import BeamJQ.Number, only: [is_numeric: 1]

  alias BeamJQ.{Number, Object, RuntimeError}

  alias BeamJQ.Evaluator.FlattenWorklist

  def run({:array, items}, depth), do: run(items, depth)
  def run(items, depth) when is_list(items), do: FlattenWorklist.run(items, depth, &decrease/1)

  def run(object, depth) when is_map(object) do
    items = Enum.map(Object.entries(object), &elem(&1, 1))
    run(items, depth)
  end

  def run(value, _depth), do: {:error, RuntimeError.invalid_iteration(value)}

  # In jq's type order, only null and the booleans precede numbers.
  def depth_order(nil), do: :lt
  def depth_order(false), do: :lt
  def depth_order(true), do: :lt

  # A finite float can be compared to zero directly in binary64.
  def depth_order(depth) when is_float(depth), do: Number.compare({:number, depth}, 0)
  def depth_order(depth) when is_numeric(depth), do: Number.compare(depth, 0)
  def depth_order(depth) when is_binary(depth) or is_list(depth) or is_map(depth), do: :gt
  def depth_order({:array, _items}), do: :gt

  defverified decrease(depth) do
    if depth_order(depth) == :eq do
      :leaf
    else
      decrement(depth)
    end
  end

  defp decrement(depth) when is_numeric(depth), do: Number.binary(:subtract, depth, 1)

  defp decrement(depth),
    do: {:error, RuntimeError.invalid_arithmetic(depth, 1, "cannot be subtracted")}
end
