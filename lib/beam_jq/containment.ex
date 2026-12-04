defmodule BeamJQ.Containment do
  @moduledoc false

  alias BeamJQ.{Comparison, Object, RuntimeError, Value}

  @max_depth 10_000

  def check(container, pattern) do
    kind = kind(container)

    if kind == kind(pattern) do
      case contains(kind, container, pattern, 0) do
        :too_deep -> {:error, RuntimeError.from_value("Containment check too deep")}
        matched? -> {:ok, matched?}
      end
    else
      {:error, RuntimeError.invalid_containment(container, pattern)}
    end
  end

  defp nested_contains(_container, _pattern, depth) when depth > @max_depth, do: :too_deep
  defp nested_contains(:missing, _pattern, _depth), do: false

  defp nested_contains(container, pattern, depth) do
    kind = kind(container)
    kind == kind(pattern) and contains(kind, container, pattern, depth)
  end

  defp contains("array", container, pattern, depth),
    do: contains_items(items(container), items(pattern), depth + 1)

  defp contains("object", container, pattern, depth),
    do: contains_fields(Object.fields(container), Object.entries(pattern), depth + 1)

  defp contains("string", _container, "", _depth), do: true

  defp contains("string", container, pattern, _depth),
    do: :binary.match(container, pattern) != :nomatch

  defp contains(_kind, container, pattern, _depth),
    do: Comparison.equal_bounded(container, pattern)

  defp contains_items(_items, [], _depth), do: true

  defp contains_items(items, [pattern | rest], depth) do
    case contains_item(items, pattern, depth) do
      true -> contains_items(items, rest, depth)
      result -> result
    end
  end

  defp contains_item([], _pattern, _depth), do: false

  defp contains_item([item | rest], pattern, depth) do
    case nested_contains(item, pattern, depth) do
      false -> contains_item(rest, pattern, depth)
      result -> result
    end
  end

  defp contains_fields(_fields, [], _depth), do: true

  defp contains_fields(fields, [{key, pattern} | rest], depth) do
    case nested_contains(Map.get(fields, key, :missing), pattern, depth) do
      true -> contains_fields(fields, rest, depth)
      result -> result
    end
  end

  # jq checks true and false as distinct kinds before comparing their values.
  defp kind(value) when is_boolean(value), do: value
  defp kind(value), do: Value.type(value)

  defp items({:array, items}), do: items
  defp items(items), do: items
end
