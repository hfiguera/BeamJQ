defmodule BeamJQ.Evaluator.Extrema do
  @moduledoc false

  def select(_mode, [], [], _compare), do: {:ok, nil}

  def select(mode, [first | items], [key | keys], compare),
    do: scan(mode, items, keys, compare, {key, first})

  defp scan(_mode, [], [], _compare, {_key, value}), do: {:ok, value}

  defp scan(mode, [value | items], [key | keys], compare, {best_key, _} = best) do
    case compare.(key, best_key) do
      :too_deep ->
        :too_deep

      comparison ->
        selected = if preferable?(mode, comparison), do: {key, value}, else: best
        scan(mode, items, keys, compare, selected)
    end
  end

  # jq keeps the first minimum and the last maximum on ties.
  defp preferable?(:min, comparison), do: comparison == :lt
  defp preferable?(:max, comparison), do: comparison != :lt
end
