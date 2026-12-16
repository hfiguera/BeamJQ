defmodule BeamJQ.Evaluator.Entries do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  alias BeamJQ.{Object, RuntimeError}

  def public(items) when is_list(items), do: {:ok, enumerate(items, 0, [], :public)}

  def public(%Object{} = object), do: run(object)

  def public(object) when is_map(object),
    do: {:ok, for({key, value} <- Object.entries(object), do: pair(key, value))}

  def public(value), do: run(value)

  def run({:array, items}), do: run(items)
  def run(items) when is_list(items), do: {:ok, {:array, enumerate(items, 0, [], :ordered)}}

  def run(object) when is_map(object) do
    entries = for {key, value} <- Object.entries(object), do: entry(key, value)
    {:ok, {:array, entries}}
  end

  def run(value), do: {:error, RuntimeError.invalid_keys(value)}

  defverified enumerate([], _index, reversed, _mode), do: :lists.reverse(reversed, [])

  defverified enumerate([value | rest], index, reversed, mode),
    do: enumerate(rest, index + 1, [indexed(mode, index, value) | reversed], mode)

  defp indexed(:public, index, value), do: pair(index, value)
  defp indexed(:ordered, index, value), do: entry({:number, index}, value)

  defverified entry(key, value) do
    %Object{fields: pair(key, value), reverse_keys: ["value", "key"]}
  end

  defp pair(key, value), do: %{"key" => key, "value" => value}
end
