defmodule BeamJQ.Evaluator.Navigation do
  @moduledoc false

  import BeamJQ.Number, only: [is_numeric: 1]

  alias BeamJQ.Path

  def subexpression(nil, pipeline), do: pipeline
  def subexpression(path, pipeline), do: [{:restore_path, path} | pipeline]

  def append(nil, _key, _value), do: nil
  def append({keys, _, mode}, key, value), do: {[key | keys], value, mode}

  def track(path, current, {:array, keys}, value), do: track(path, current, keys, value)

  def track({keys, expected, mode}, current, added, value) when expected === current,
    do: {:lists.reverse(added, keys), value, mode}

  def track(path, _current, _added, _value), do: path

  def binding_changes_path?({keys, expected, {_, id}}, value, {id, origin})
      when value === expected and value not in [nil, true, false] do
    # Equal values read from separate locations in the input are distinct jq values.
    separate_locations?(ordered_location(origin, []), ordered_location(keys, []))
  end

  def binding_changes_path?(_path, _value, _origin), do: false

  def separate_locations?([key | left], [key | right]), do: separate_locations?(left, right)

  def separate_locations?([left | _], [right | _])
      when (is_binary(left) and is_binary(right)) or
             (is_integer(left) and left >= 0 and is_integer(right) and right >= 0),
      do: true

  def separate_locations?(_left, _right), do: false

  # Preserve the selectors emitted by path/1. Compare numeric selectors by the
  # index the array reader uses, so different spellings can refer to one slot.
  defp ordered_location([], ordered), do: ordered

  defp ordered_location([key | rest], ordered) do
    selector = if is_numeric(key), do: Path.index(key), else: key
    ordered_location(rest, [selector | ordered])
  end
end
