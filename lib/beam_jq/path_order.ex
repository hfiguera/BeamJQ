defmodule BeamJQ.PathOrder do
  @moduledoc false

  alias BeamJQ.{Comparison, Object}

  def sort(paths) do
    if ordered_values?(paths), do: sort_ordered(paths), else: sort_unordered(paths)
  end

  defp sort_ordered(paths), do: merge_runs(singletons(paths))

  # IEEE-number wrappers can compare via binary64 against exact decimals.
  # Retain the existing sort for batches that can include unordered keys.
  defp sort_unordered(paths), do: :lists.sort(&before?/2, paths)

  defp before?(left, right), do: Comparison.compare(left, right) != :gt

  defp ordered_values?([]), do: true
  defp ordered_values?([value | rest]), do: ordered_value?(value) and ordered_values?(rest)

  defp ordered_value?({:array, items}), do: ordered_values?(items)
  defp ordered_value?(items) when is_list(items), do: ordered_values?(items)

  defp ordered_value?(value) when is_map(value),
    do: ordered_values?(Map.values(Object.fields(value)))

  defp ordered_value?({:decimal, _, _, _, _}), do: true

  defp ordered_value?(value),
    do: is_number(value) or is_binary(value) or is_boolean(value) or is_nil(value)

  defp singletons([]), do: []
  defp singletons([path | rest]), do: [[path] | singletons(rest)]

  defp merge_runs([]), do: []
  defp merge_runs([run]), do: run
  defp merge_runs(runs), do: merge_runs(merge_pairs(runs))

  defp merge_pairs([left, right | rest]), do: [merge(left, right) | merge_pairs(rest)]
  defp merge_pairs(runs), do: runs

  defp merge([], right), do: right
  defp merge(left, []), do: left

  defp merge([left | left_rest] = left_run, [right | right_rest] = right_run) do
    if before?(left, right) do
      [left | merge(left_rest, right_run)]
    else
      [right | merge(left_run, right_rest)]
    end
  end
end
