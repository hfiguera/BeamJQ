defmodule BeamJQ.ArrayDeletion do
  @moduledoc false

  def position(index, size) when index < 0, do: size + index
  def position(index, _size), do: index

  def clip_bound(bound, size), do: bound |> position(size) |> max(0) |> min(size)

  def slice_span(first, last) do
    start = floor(first)
    {start, max(start, ceil(last))}
  end

  def slice(items, start, stop), do: :lists.sublist(:lists.nthtail(start, items), stop - start)

  def splice(items, start, stop, replacement) do
    {prefix, rest} = :lists.split(start, items)
    prefix ++ replacement ++ :lists.nthtail(stop - start, rest)
  end

  def index_span(index, offset) do
    position = index + offset
    {position, position + 1}
  end

  def discard(items, spans), do: discard(items, collect(spans, %{}), 0)

  defp collect([], positions), do: positions

  defp collect([{first, last} | rest], positions) do
    collect(rest, mark(positions, first, last))
  end

  defp mark(positions, first, last) when first < last do
    mark(Map.put(positions, first, true), first + 1, last)
  end

  defp mark(positions, _first, _last), do: positions

  defp discard([], _positions, _position), do: []

  defp discard([item | rest], positions, position) do
    if Map.get(positions, position) do
      discard(rest, positions, position + 1)
    else
      [item | discard(rest, positions, position + 1)]
    end
  end
end
