defmodule BeamJQ.Evaluator.Matching do
  @moduledoc false

  def indices([], _pattern, _index, matches, _equal),
    do: {:ok, {:array, :lists.reverse(matches, [])}}

  def indices(_items, [], _index, _matches, _equal), do: {:ok, {:array, []}}

  def indices([_ | rest] = items, pattern, index, matches, equal) do
    case window(items, pattern, true, equal) do
      true -> indices(rest, pattern, index + 1, [index | matches], equal)
      false -> indices(rest, pattern, index + 1, matches, equal)
      :too_deep -> :too_deep
    end
  end

  defp window(_items, [], matched?, _equal), do: matched?
  defp window([], [_ | _], _matched?, _equal), do: false

  defp window([item | rest], [expected | pattern], matched?, equal) do
    # jq can encounter an equality error after a mismatch in the same window.
    case equal.(item, expected) do
      :too_deep -> :too_deep
      equal? -> window(rest, pattern, matched? and equal?, equal)
    end
  end

  def contains_items(_items, [], _depth, _compare), do: true

  def contains_items(items, [pattern | rest], depth, compare) do
    case contains_item(items, pattern, depth, compare) do
      true -> contains_items(items, rest, depth, compare)
      result -> result
    end
  end

  defp contains_item([], _pattern, _depth, _compare), do: false

  defp contains_item([item | rest], pattern, depth, compare) do
    case compare.(item, pattern, depth) do
      false -> contains_item(rest, pattern, depth, compare)
      result -> result
    end
  end

  def contains_fields(_fields, [], _depth, _compare), do: true

  def contains_fields(fields, [{key, pattern} | rest], depth, compare) do
    case compare.(Map.get(fields, key, :missing), pattern, depth) do
      true -> contains_fields(fields, rest, depth, compare)
      result -> result
    end
  end
end
