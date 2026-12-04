defmodule BeamJQ.Evaluator.ArraySearch do
  @moduledoc false

  def search(entries, target, compare) do
    seek(entries, target, compare, 0, tuple_size(entries))
  end

  defp seek(_entries, _target, _compare, start, start), do: {:ok, {:number, -1 - start}}

  defp seek(entries, target, compare, start, stop) do
    middle = div(start + stop, 2)

    case compare.(target, elem(entries, middle)) do
      :eq -> {:ok, {:number, middle}}
      :lt -> seek(entries, target, compare, start, middle)
      :gt -> seek(entries, target, compare, middle + 1, stop)
      :too_deep -> :too_deep
    end
  end
end
