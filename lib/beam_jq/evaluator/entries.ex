defmodule BeamJQ.Evaluator.Entries do
  @moduledoc false

  alias BeamJQ.{Object, RuntimeError}

  def run({:array, items}), do: run(items)
  def run(items) when is_list(items), do: {:ok, {:array, enumerate(items, 0, [])}}

  def run(object) when is_map(object) do
    entries = for {key, value} <- Object.entries(object), do: entry(key, value)
    {:ok, {:array, entries}}
  end

  def run(value), do: {:error, RuntimeError.invalid_keys(value)}

  defp enumerate([], _index, reversed), do: :lists.reverse(reversed, [])

  defp enumerate([value | rest], index, reversed),
    do: enumerate(rest, index + 1, [entry({:number, index}, value) | reversed])

  defp entry(key, value) do
    %Object{fields: %{"key" => key, "value" => value}, reverse_keys: ["value", "key"]}
  end
end
