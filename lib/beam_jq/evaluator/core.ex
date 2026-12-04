defmodule BeamJQ.Evaluator.Core do
  @moduledoc false

  # Describe the next operation without pulling the input or running a continuation.
  def step(:identity, current, _pipeline, _pending, _context), do: {:emit, current}
  def step(:empty, _current, _pipeline, _pending, _context), do: :advance
  def step({:literal, value}, _current, _pipeline, _pending, _context), do: {:emit_changed, value}

  def step(:inputs, current, pipeline, pending, context) do
    {:read_inputs, [{:inputs, current, pipeline, context} | pending]}
  end

  def step({:comma, []}, _current, _pipeline, _pending, _context), do: :advance

  def step({:comma, [last]}, current, pipeline, pending, _context),
    do: {:evaluate, last, current, pipeline, pending}

  def step({:comma, [first | rest]}, current, pipeline, pending, context) do
    remaining = {{:comma, rest}, current, pipeline, context}
    {:evaluate, first, current, pipeline, [remaining | pending]}
  end

  def step({:pipe, left, right}, current, pipeline, pending, _context),
    do: {:evaluate, left, current, [right | pipeline], pending}
end
