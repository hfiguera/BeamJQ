defmodule BeamJQ.Containment do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  alias BeamJQ.{Comparison, Object, RuntimeError, Value}
  alias BeamJQ.Evaluator.Matching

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

  defverified nested_contains(_container, _pattern, depth) when depth > @max_depth, do: :too_deep
  defverified nested_contains(:missing, _pattern, _depth), do: false

  defverified nested_contains(container, pattern, depth) do
    kind = kind(container)
    kind == kind(pattern) and contains(kind, container, pattern, depth)
  end

  defp contains("array", container, pattern, depth),
    do: Matching.contains_items(items(container), items(pattern), depth + 1, &nested_contains/3)

  defp contains("object", container, pattern, depth),
    do:
      Matching.contains_fields(
        Object.fields(container),
        Object.entries(pattern),
        depth + 1,
        &nested_contains/3
      )

  defp contains("string", _container, "", _depth), do: true

  defp contains("string", container, pattern, _depth),
    do: :binary.match(container, pattern) != :nomatch

  defp contains(_kind, container, pattern, _depth),
    do: Comparison.equal_bounded(container, pattern)

  # jq checks true and false as distinct kinds before comparing their values.
  defp kind(value) when is_boolean(value), do: value
  defp kind(value), do: Value.type(value)

  defp items({:array, items}), do: items
  defp items(items), do: items
end
