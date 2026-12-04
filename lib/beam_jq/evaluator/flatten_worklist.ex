defmodule BeamJQ.Evaluator.FlattenWorklist do
  @moduledoc false

  def run(items, depth, decrease), do: collect([{items, depth}], [], decrease)

  defp collect([], output, _decrease), do: {:ok, {:array, :lists.reverse(output, [])}}
  defp collect([{[], _depth} | rest], output, decrease), do: collect(rest, output, decrease)

  defp collect([{[item | remaining], depth} | rest], output, decrease) do
    pending = [{remaining, depth} | rest]

    case descend(item, depth, decrease) do
      :leaf -> collect(pending, [item | output], decrease)
      {:ok, children, next_depth} -> collect([{children, next_depth} | pending], output, decrease)
      {:error, _} = error -> error
    end
  end

  defp descend({:array, items}, depth, decrease), do: descend(items, depth, decrease)
  defp descend(items, :unbounded, _decrease) when is_list(items), do: {:ok, items, :unbounded}

  defp descend(items, depth, decrease) when is_list(items) do
    case decrease.(depth) do
      {:ok, next_depth} -> {:ok, items, next_depth}
      terminal -> terminal
    end
  end

  defp descend(_item, _depth, _decrease), do: :leaf
end
