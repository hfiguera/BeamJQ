defmodule BeamJQ.Evaluator.ArrayIndex do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  alias BeamJQ.{ArrayDeletion, Path}

  # Block n points to the original list after dropping n * @stride cells.
  # Reusing tails preserves element identity and avoids copying the array.
  @stride 32

  def read({:array, items}, key, state), do: read(items, key, state)

  def read(items, key, state) do
    case Path.index(key) do
      :nan -> {nil, state}
      index when index >= 0 and index < @stride -> {Enum.at(items, index), state}
      index -> lookup(items, index, state)
    end
  end

  defp lookup(items, index, %{array_index: {previous, cache}} = state) do
    # Structural equality would scan the list and could substitute a different
    # container for a shared value. Only reuse the exact immutable list.
    if :erts_debug.same(items, previous) do
      repeated(items, index, cache, state)
    else
      direct(items, index, :once, state)
    end
  end

  defp lookup(items, index, state), do: direct(items, index, :once, state)

  # Walking the list directly is cheaper for one or two deep reads.
  defp direct(items, index, next, state) do
    value = if index == -1, do: List.last(items), else: Enum.at(items, index)

    # A top-level read without a pending branch typically runs just once.
    case state do
      %{pending: [], each_input?: true} -> {value, state}
      _ -> {value, Map.put(state, :array_index, {items, next})}
    end
  end

  defp repeated(items, index, :once, state), do: direct(items, index, {nil, %{}}, state)

  defp repeated(items, index, {known_size, blocks}, state) do
    size = if index < 0 and is_nil(known_size), do: length(items), else: known_size
    position = ArrayDeletion.position(index, size)
    {value, updated} = fetch(items, position, blocks)

    if size == known_size and map_size(updated) == map_size(blocks) do
      {value, state}
    else
      {value, %{state | array_index: {items, {size, updated}}}}
    end
  end

  defp fetch(_items, position, blocks) when position < 0, do: {nil, blocks}

  defp fetch(items, position, blocks) when position < @stride,
    do: {Enum.at(items, position), blocks}

  defp fetch(items, position, blocks) do
    {block, offset} = address(position)

    case Map.fetch(blocks, block) do
      {:ok, tail} ->
        {Enum.at(tail, offset), blocks}

      :error ->
        last = map_size(blocks)
        {tail, blocks} = extend(Map.get(blocks, last, items), last, block, blocks)
        {Enum.at(tail, offset), blocks}
    end
  end

  defverified address(position), do: {div(position, @stride), rem(position, @stride)}

  defp extend([], _last, _target, blocks), do: {[], blocks}
  defp extend(tail, target, target, blocks), do: {tail, blocks}

  defp extend(tail, last, target, blocks) do
    next = Enum.drop(tail, @stride)
    extend(next, last + 1, target, Map.put(blocks, last + 1, next))
  end
end
