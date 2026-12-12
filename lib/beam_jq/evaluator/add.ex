defmodule BeamJQ.Evaluator.Add do
  @moduledoc false

  alias BeamJQ.Operators

  defguardp array(value)
            when is_list(value) or
                   (is_tuple(value) and tuple_size(value) == 2 and elem(value, 0) == :array)

  # A materialized array can drive the same accumulator without scheduling
  # an iteration frame and replacing the pending sum for every element.
  def array_sum(value), do: sum(items(value), nil)

  defp sum([], acc), do: {:ok, finish(acc)}

  defp sum([value | rest], acc) do
    case push(acc, value) do
      {:ok, next} -> sum(rest, next)
      {:error, _} = error -> error
    end
  end

  # Keep a single array unchanged, including its identity. Starting at the
  # second array, store segments newest first so each prefix is copied once.
  def push(sum, nil), do: {:ok, sum}

  def push({:segments, segments}, value) when array(value),
    do: {:ok, {:segments, [items(value) | segments]}}

  def push(left, right) when array(left) and array(right),
    do: {:ok, {:segments, [items(right), items(left)]}}

  # A type error must show the complete sum so far and stop the generator.
  def push(sum, value), do: Operators.binary(:add, finish(sum), value)

  def finish({:segments, [last | earlier]}),
    do: {:array, :lists.foldl(&Kernel.++/2, last, earlier)}

  def finish(value), do: value

  defp items({:array, items}), do: items
  defp items(items), do: items
end
