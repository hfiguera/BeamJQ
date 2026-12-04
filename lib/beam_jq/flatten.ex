defmodule BeamJQ.Flatten do
  @moduledoc false

  alias BeamJQ.{Comparison, Object, Operators, RuntimeError}
  alias BeamJQ.Evaluator.FlattenWorklist

  def run({:array, items}, depth), do: run(items, depth)
  def run(items, depth) when is_list(items), do: FlattenWorklist.run(items, depth, &decrease/1)

  def run(object, depth) when is_map(object) do
    items = Enum.map(Object.entries(object), &elem(&1, 1))
    run(items, depth)
  end

  def run(value, _depth), do: {:error, RuntimeError.invalid_iteration(value)}

  defp decrease(depth) do
    if Comparison.compare(depth, 0) == :eq do
      :leaf
    else
      Operators.binary(:subtract, depth, 1)
    end
  end
end
