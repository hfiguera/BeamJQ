defmodule BeamJQ.Evaluator.Counters do
  @moduledoc false

  # Shared by the stream and its isolated collectors.
  @labels 1
  @inputs 2

  def new, do: :atomics.new(2, signed: false)
  def next_label(counters), do: :atomics.add_get(counters, @labels, 1) - 1
  def count_input(counters), do: :atomics.add(counters, @inputs, 1)
  def input_count(counters), do: :atomics.get(counters, @inputs)
end
