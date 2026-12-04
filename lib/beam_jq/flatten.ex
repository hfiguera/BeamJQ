defmodule BeamJQ.Flatten do
  @moduledoc false

  alias BeamJQ.{Comparison, Object, Operators, RuntimeError}

  def run({:array, items}, depth), do: run(items, depth)
  def run(items, depth) when is_list(items), do: collect([{items, depth}], [])

  def run(object, depth) when is_map(object) do
    items = Enum.map(Object.entries(object), &elem(&1, 1))
    run(items, depth)
  end

  def run(value, _depth), do: {:error, RuntimeError.invalid_iteration(value)}

  defp collect([], output), do: {:ok, {:array, Enum.reverse(output)}}
  defp collect([{[], _depth} | rest], output), do: collect(rest, output)

  defp collect([{[item | remaining], depth} | rest], output) do
    pending = [{remaining, depth} | rest]

    case descend(item, depth) do
      :leaf -> collect(pending, [item | output])
      {:ok, children, depth} -> collect([{children, depth} | pending], output)
      {:error, _} = error -> error
    end
  end

  defp descend({:array, items}, depth), do: descend(items, depth)
  defp descend(items, :unbounded) when is_list(items), do: {:ok, items, :unbounded}

  defp descend(items, depth) when is_list(items) do
    if Comparison.compare(depth, 0) == :eq do
      :leaf
    else
      with {:ok, next_depth} <- Operators.binary(:subtract, depth, 1) do
        {:ok, items, next_depth}
      end
    end
  end

  defp descend(_item, _depth), do: :leaf
end
