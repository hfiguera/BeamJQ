defmodule BeamJQ.Evaluator.Core do
  @moduledoc false

  alias BeamJQ.{Comparison, Flatten, Number, Operators}

  def truthy?(nil), do: false
  def truthy?(false), do: false
  def truthy?(_value), do: true

  # Describe the next operation without pulling the input or running a continuation.
  def step(:identity, current, _pipeline, _pending, _context), do: {:emit, current}
  def step(:not, current, _pipeline, _pending, _context), do: {:emit, not truthy?(current)}
  def step(:truthy, current, _pipeline, _pending, _context), do: {:emit, truthy?(current)}
  def step(:empty, _current, _pipeline, _pending, _context), do: :advance
  def step(:input, _current, _pipeline, _pending, _context), do: {:read_input, "break"}
  def step(:halt, _current, _pipeline, _pending, _context), do: :halt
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

  def step({:raise, filter}, current, pipeline, pending, _context),
    do: {:evaluate, filter, current, [:raise_result | pipeline], pending}

  def step({:conditional, condition, on_true, on_false}, current, pipeline, _pending, _context) do
    branch = {:condition_result, on_true, on_false, current}
    {:subexpression, condition, current, [branch | pipeline]}
  end

  def step({:condition_result, on_true, on_false, current}, value, pipeline, pending, _context) do
    filter = if truthy?(value), do: on_true, else: on_false
    {:evaluate, filter, current, pipeline, pending}
  end

  def stop(event, %{source: source, pending: _} = state),
    do: {[event], %{state | source: {:stopped, source}, pending: []}}

  def stop_with_error(%BeamJQ.RuntimeError{} = error, status, state),
    do: stop({:halt_error, %{error | exit_status: status}}, state)

  def input_metadata(:input_filename, _filename, _count, {:unopened, _values}), do: nil
  def input_metadata(:input_filename, filename, _count, _source), do: filename
  def input_metadata(:input_line_number, _filename, count, _source), do: {:number, count}

  def report_action(callback, value) do
    if truthy?(callback), do: {:report, callback, value}, else: {:emit, value}
  end

  def range_finished?(current, bound, :unit), do: Number.double_gte?(current, bound)

  def range_finished?(current, bound, {direction, _step}),
    do: Comparison.compare(current, bound) != direction

  def range_successor(current, :unit), do: Operators.binary(:add, current, 1)
  def range_successor(current, {_direction, step}), do: Operators.binary(:add, current, step)

  def range_mode(:gt, step), do: {:lt, step}
  def range_mode(:lt, step), do: {:gt, step}
  def range_mode(:eq, _step), do: :advance

  def flatten_depth_action(depth) do
    case Flatten.depth_order(depth) do
      :lt -> {:error, "flatten depth must not be negative"}
      _order -> :run
    end
  end

  def limit_action(:gt), do: :start_generator
  def limit_action(:eq), do: :advance
  def limit_action(:lt), do: {:error, "limit doesn't support negative count"}

  def range_action(true, _current, _bound, _mode, _pipeline, _pending, _context), do: :advance

  def range_action(false, current, bound, mode, pipeline, pending, context) do
    continuation = {:range_next, {current, bound, mode}, pipeline, context}
    {:emit, current, [continuation | pending]}
  end

  def compound_frame(operator, target, original),
    do: {:compound_value, operator, target, original}

  def access_action({:error, _error}, true), do: :advance
  def access_action(result, _optional?), do: result

  def binary_right_frame(operator, left, original), do: {:right_operand, operator, left, original}

  def binary_left_step(operator, left, right, original, pipeline),
    do: {left, original, [{:left_operand, operator, right} | pipeline]}

  def array_item([], _index, _pipeline, _pending, _context), do: :advance

  def array_item([value], _index, _pipeline, pending, _context),
    do: {:emit, value, pending}

  def array_item([value, next | rest], index, pipeline, pending, context) do
    resume = {:array_items, {[next | rest], index + 1}, pipeline, context}
    {:emit, value, [resume | pending]}
  end

  def object_item([key], fields, _pipeline, pending, _context),
    do: {key, Map.fetch!(fields, key), pending}

  def object_item([key, next | rest], fields, pipeline, pending, context) do
    resume = {:constructed_items, {[next | rest], fields}, pipeline, context}
    {key, Map.fetch!(fields, key), [resume | pending]}
  end

  def object_key_frame(value_filter, object, members, original),
    do: {:object_key, value_filter, object, members, original}

  def object_value_step(key, value_filter, object, members, original, pipeline) do
    frame = {:object_value, key, object, members, original}
    value_filter = if value_filter === :shorthand, do: {:access, key}, else: value_filter
    {value_filter, original, [frame | pipeline]}
  end

  def object_member_action(key) when is_binary(key), do: :write
  def object_member_action(_key), do: :invalid_key

  def schedule_recursion(step, current, pipeline, pending, context) do
    explore = {step, current, [{:recurse, step} | pipeline], context}
    {current, [explore | pending]}
  end

  def quantifier_result(value, decisive) do
    if truthy?(value) == decisive, do: {:emit, decisive}, else: :advance
  end

  def quantifier_default(decisive), do: {:literal, not decisive}

  def schedule_alternative(id, right, current, pipeline, pending, context) do
    fallback = {id, :alternative_fallback, right, current, pipeline, context}
    {[{:alternative_result, id} | pipeline], [fallback | pending]}
  end

  def alternative_output(value, id, pending) do
    if truthy?(value), do: {:emit, value, List.keydelete(pending, id, 0)}, else: :advance
  end
end
