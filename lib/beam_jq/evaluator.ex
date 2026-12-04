defmodule BeamJQ.Evaluator do
  @moduledoc false

  import BeamJQ.Number, only: [is_numeric: 1]

  alias BeamJQ.{
    Comparison,
    Containment,
    Decimal,
    Flatten,
    Format,
    JSON,
    Modules,
    Number,
    Numeric,
    Object,
    Operators,
    Ordering,
    Path,
    Program,
    RegexEngine,
    RuntimeError,
    Time,
    Value
  }

  @empty_scope %{variables: %{}, functions: %{}}

  @spec stream(Program.t(), Enumerable.t(), boolean(), :emit | :raise, keyword()) ::
          Enumerable.t()
  def stream(program, values, null_input, on_error, options) do
    program
    |> events(values, null_input, options)
    |> Stream.flat_map(&output(&1, on_error))
  end

  @spec events(Program.t(), Enumerable.t(), boolean(), keyword()) :: Enumerable.t()
  def events(%Program{filter: filter}, values, null_input, options) do
    Stream.resource(
      fn ->
        pending = if null_input, do: [{filter, nil, [], {@empty_scope, nil}}], else: []

        %{
          source: {:unopened, values},
          pending: pending,
          filter: filter,
          counters: :atomics.new(2, signed: false),
          time_zone: options[:time_zone],
          input_filename: options[:input_filename],
          callbacks: %{debug: options[:on_debug], stderr: options[:on_stderr]},
          each_input?: not null_input,
          scope: @empty_scope,
          path: nil
        }
      end,
      &advance/1,
      &close/1
    )
  end

  defp advance(%{source: {:stopped, _}} = state), do: {:halt, state}
  defp advance(%{pending: [], each_input?: false} = state), do: {:halt, state}

  defp advance(%{pending: [], filter: filter} = state) do
    read_input(
      state,
      fn value, state ->
        evaluate(filter, value, [], %{state | scope: @empty_scope, path: nil})
      end,
      &{:halt, &1}
    )
  end

  defp advance(%{pending: [{{:handler_boundary, _}, _handler, _context} | pending]} = state) do
    advance(%{state | pending: pending})
  end

  defp advance(%{pending: [{_id, {frame, _value}} | pending]} = state)
       when frame in [:reduce_input, :limit_remaining] do
    advance(%{state | pending: pending})
  end

  defp advance(
         %{pending: [{_id, {:fold_finish, value, :reduce, pipeline, context}} | pending]} = state
       ) do
    emit(value, pipeline, resume(state, pending, context))
  end

  defp advance(
         %{pending: [{_id, {:fold_finish, _value, {:foreach, _}, _pipeline, _scope}} | pending]} =
           state
       ) do
    advance(%{state | pending: pending})
  end

  defp advance(
         %{
           pending: [{_id, :alternative_fallback, fallback, current, pipeline, context} | pending]
         } =
           state
       ) do
    evaluate(fallback, current, pipeline, resume(state, pending, context))
  end

  defp advance(%{pending: [{filter, current, pipeline, context} | pending]} = state) do
    evaluate(filter, current, pipeline, resume(state, pending, context))
  end

  defp context(state), do: {state.scope, state.path}

  defp resume(state, pending, {scope, path}),
    do: %{state | pending: pending, scope: scope, path: path}

  defp defer(filter, current, pipeline, state) do
    frame = {filter, current, pipeline, context(state)}
    %{state | pending: [frame | state.pending]}
  end

  defp evaluate(:identity, current, pipeline, state), do: emit(current, pipeline, state)
  defp evaluate(:empty, _current, _pipeline, state), do: advance(state)

  defp evaluate(:new_label, _current, pipeline, state) do
    # Isolated collectors share the counter with the stream that created them.
    number = :atomics.add_get(state.counters, 1, 1) - 1
    emit_changed(Object.put(%Object{}, "__jq", {:number, number}), pipeline, state)
  end

  defp evaluate(:input_filename, _current, pipeline, state) do
    filename = if :atomics.get(state.counters, 2) > 0, do: state.input_filename
    emit_changed(filename, pipeline, state)
  end

  defp evaluate(:input_line_number, _current, pipeline, state),
    do: emit_changed({:number, :atomics.get(state.counters, 2)}, pipeline, state)

  defp evaluate({:report, channel}, current, pipeline, state) do
    if callback = Map.fetch!(state.callbacks, channel), do: callback.(to_value(current))
    emit(current, pipeline, state)
  end

  defp evaluate(:halt, _current, _pipeline, state), do: stop(:halt, state)

  defp evaluate({:halt_error, code}, current, pipeline, state) do
    subexpression(code, current, [{:halt_code, current} | pipeline], state)
  end

  defp evaluate({:literal, value}, _current, pipeline, state),
    do: emit_changed(value, pipeline, state)

  defp evaluate(:not, current, pipeline, state), do: emit(not truthy?(current), pipeline, state)
  defp evaluate(:truthy, current, pipeline, state), do: emit(truthy?(current), pipeline, state)

  defp evaluate(:type, current, pipeline, state),
    do: emit_changed(Value.type(current), pipeline, state)

  defp evaluate(:keys, current, pipeline, state),
    do: emit_operation(Value.keys(current), pipeline, state)

  defp evaluate(:keys_unsorted, current, pipeline, state),
    do: emit_operation(Value.keys_unsorted(current), pipeline, state)

  defp evaluate(:utf8bytelength, current, pipeline, state),
    do: emit_operation(Value.utf8bytelength(current), pipeline, state)

  defp evaluate(:toboolean, current, pipeline, state) when is_boolean(current),
    do: emit(current, pipeline, state)

  defp evaluate(:toboolean, current, pipeline, state),
    do: emit_operation(Value.toboolean(current), pipeline, state)

  defp evaluate({:number_predicate, predicate}, current, pipeline, state),
    do: emit_changed(Numeric.predicate(predicate, current), pipeline, state)

  defp evaluate({:numeric, operation, []}, current, pipeline, state),
    do: emit_operation(Numeric.run(operation, [current]), pipeline, state)

  defp evaluate({:numeric, operation, arguments}, current, pipeline, state),
    do: numeric_arguments(Enum.reverse(arguments), [], operation, current, pipeline, state)

  defp evaluate({:module_metadata, context}, current, pipeline, state),
    do: emit_operation(Modules.metadata(current, context), pipeline, state)

  defp evaluate(:env, _current, pipeline, state),
    do: emit_changed(Object.from_map(System.get_env()), pipeline, state)

  defp evaluate(:now, _current, pipeline, state), do: emit_changed(Time.now(), pipeline, state)

  defp evaluate({:time, mode}, current, pipeline, state),
    do: emit_operation(Time.run(mode, current, state.time_zone), pipeline, state)

  defp evaluate({:time_format, mode, pattern}, current, pipeline, state) do
    subexpression(pattern, current, [{:time_format_result, mode, current} | pipeline], state)
  end

  defp evaluate({:lookup, mode, target}, current, pipeline, state) do
    subexpression(target, current, [{:lookup_result, mode, current} | pipeline], state)
  end

  defp evaluate(:explode, current, pipeline, state),
    do: emit_operation(Value.explode(current), pipeline, state)

  defp evaluate(:implode, current, pipeline, state),
    do: emit_operation(Value.implode(current), pipeline, state)

  defp evaluate(:join_value, current, pipeline, state),
    do: emit_changed(Value.join_value(current), pipeline, state)

  defp evaluate(:tonumber, current, pipeline, state) when is_numeric(current),
    do: emit(current, pipeline, state)

  defp evaluate(:tonumber, current, pipeline, state),
    do: emit_operation(Value.tonumber(current), pipeline, state)

  defp evaluate(:tostring, current, pipeline, state) when is_binary(current),
    do: emit(current, pipeline, state)

  defp evaluate(:tostring, current, pipeline, state),
    do: emit_changed(JSON.encode(current), pipeline, state)

  defp evaluate(:tojson, current, pipeline, state),
    do: emit_changed(JSON.encode(current), pipeline, state)

  defp evaluate(:fromjson, current, pipeline, state),
    do: emit_operation(JSON.decode(current), pipeline, state)

  defp evaluate({:format_value, name}, current, pipeline, state),
    do: emit_operation(Format.run(name, current), pipeline, state)

  defp evaluate({:format_filter, filter}, current, pipeline, state),
    do: subexpression(filter, current, [{:format_result, current} | pipeline], state)

  # A computed number keeps its jq identity if its magnitude is already unchanged.
  defp evaluate(:length, {:number, _} = current, pipeline, state),
    do: emit(Number.absolute(current), pipeline, state)

  defp evaluate(:length, current, pipeline, state),
    do: emit_operation(Value.length(current), pipeline, state)

  defp evaluate({:has, key}, current, pipeline, state) do
    subexpression(key, current, [{:has_result, current} | pipeline], state)
  end

  defp evaluate({:order, mode}, current, pipeline, state),
    do: emit_order(mode, Ordering.order(mode, current), pipeline, state)

  defp evaluate({:order_by, mode, keys}, current, pipeline, state) do
    subexpression(keys, current, [{:order_by_result, mode, current} | pipeline], state)
  end

  defp evaluate({:quantify, decisive, generator, condition}, current, pipeline, state) do
    # Keep the search's pending branches local so a match stops the search alone.
    scan =
      isolate(
        generator,
        current,
        [condition, {:truthiness_match, decisive}],
        state,
        context(state)
      )

    finish_search(advance(scan), {:literal, not decisive}, pipeline, state)
  end

  defp evaluate(:flatten, current, pipeline, state),
    do: flatten(current, :unbounded, pipeline, state)

  defp evaluate({:flatten, depth}, current, pipeline, state) do
    subexpression(depth, current, [{:flatten_depth, current} | pipeline], state)
  end

  defp evaluate({:range, start, stop}, current, pipeline, state) do
    evaluate(start, current, [{:range_start, stop, current, state.path} | pipeline], state)
  end

  defp evaluate({:range, start, stop, step}, current, pipeline, state) do
    subexpression(start, current, [{:stepped_start, stop, step, current} | pipeline], state)
  end

  defp evaluate(:range_next, {current, stop, mode}, pipeline, state) do
    step = range_step(mode)

    emit_operation(
      Operators.binary(:add, current, step),
      [{:range_continue, stop, mode} | pipeline],
      state
    )
  end

  defp evaluate({:limit, count, generator}, current, pipeline, state) do
    subexpression(count, current, [{:limit_count, generator, current} | pipeline], state)
  end

  defp evaluate({:first, generator}, current, pipeline, state) do
    scan = isolate(generator, current, [], state, context(state))
    finish_search(advance(scan), :empty, pipeline, state)
  end

  defp evaluate({:last, generator}, current, pipeline, state) do
    scan = isolate(generator, current, [], state, context(state))
    result = last_result(advance(scan), {:halt, state.path}, state.path)
    finish_search(result, :empty, pipeline, state)
  end

  defp evaluate({:nth, index, generator}, current, pipeline, state) do
    subexpression(index, current, [{:nth_index, generator, current} | pipeline], state)
  end

  defp evaluate({:indices, pattern}, current, pipeline, state) do
    subexpression(pattern, current, [{:indices_result, current} | pipeline], state)
  end

  defp evaluate({:contains, pattern}, current, pipeline, state) do
    subexpression(pattern, current, [{:contains_result, current} | pipeline], state)
  end

  defp evaluate({:split, separator}, current, pipeline, state) do
    subexpression(separator, current, [{:split_result, current} | pipeline], state)
  end

  defp evaluate({:regex_split, pattern, flags}, current, pipeline, state) do
    subexpression(pattern, current, [{:regex_split_pattern, flags, current} | pipeline], state)
  end

  defp evaluate({:regex_match, pattern, flags, test}, current, pipeline, state) do
    next = {:regex_testmode, pattern, flags, current}
    subexpression(test, current, [next | pipeline], state)
  end

  defp evaluate({:string_predicate, name, pattern}, current, pipeline, state) do
    subexpression(pattern, current, [{:string_predicate_result, name, current} | pipeline], state)
  end

  defp evaluate({:trim, direction}, current, pipeline, state) do
    case Value.trim(direction, current) do
      {:ok, ^current} -> emit(current, pipeline, state)
      result -> emit_operation(result, pipeline, state)
    end
  end

  defp evaluate({:variable, slot}, _current, pipeline, state) do
    {value, origin} = Map.fetch!(state.scope.variables, slot)
    emit_binding_value(value, origin, pipeline, state)
  end

  defp evaluate(
         {:bind, slot, source, body},
         current,
         pipeline,
         %{path: {keys, expected, {_, id}} = path} = state
       )
       when is_reference(id) do
    continuation = {:binding_result, slot, body, current, {:capture, path}}

    evaluate(source, current, [continuation | pipeline], %{
      state
      | path: {keys, expected, {:binding, id}}
    })
  end

  defp evaluate({:bind, slot, source, body}, current, pipeline, state) do
    binding = {:binding_result, slot, body, current, :ordinary}
    subexpression(source, current, [binding | pipeline], state)
  end

  defp evaluate({:destructure, binding, source, body}, current, pipeline, state) do
    next = {:destructure_input, binding, body, current}
    subexpression(source, current, [next | pipeline], state)
  end

  defp evaluate({:pattern_match, matcher, slots, next}, item, pipeline, state) do
    subexpression(matcher, item, [{:pattern_values, slots, next} | pipeline], state)
  end

  defp evaluate({:pattern_fallback, item, binding, next}, _error, pipeline, state) do
    match_pattern(item, binding, next, pipeline, state)
  end

  defp evaluate({:fold, source, slot, initial, update, :reduce}, current, pipeline, state) do
    id = make_ref()
    initialize = {:fold_initial, source, slot, update, :reduce, id}
    pending = [{id, {:reduce_input, current}} | state.pending]
    evaluate(initial, current, [initialize | pipeline], %{state | pending: pending})
  end

  defp evaluate(
         {:fold, source, slot, initial, update, {:foreach, _} = mode},
         current,
         pipeline,
         state
       ) do
    initialize = {:fold_initial, source, slot, update, mode, current}
    evaluate(initial, current, [initialize | pipeline], state)
  end

  defp evaluate({:define, id, params, body, continuation}, current, pipeline, state) do
    closure = {:definition, params, body, state.scope}
    scope = %{state.scope | functions: Map.put(state.scope.functions, id, closure)}
    in_scope(continuation, current, pipeline, scope, state)
  end

  defp evaluate({:call, id, arguments}, current, pipeline, state) do
    closure = Map.fetch!(state.scope.functions, id)
    call(closure, id, arguments, current, pipeline, state)
  end

  defp evaluate({:conditional, condition, on_true, on_false}, current, pipeline, state) do
    branch = {:condition_result, on_true, on_false, current}
    subexpression(condition, current, [branch | pipeline], state)
  end

  defp evaluate({:alternative, left, right}, current, pipeline, state) do
    id = make_ref()
    fallback = {id, :alternative_fallback, right, current, pipeline, context(state)}

    evaluate(left, current, [{:alternative_result, id} | pipeline], %{
      state
      | pending: [fallback | state.pending]
    })
  end

  defp evaluate({:try, body, handler}, current, pipeline, state) do
    boundary = {:handler_boundary, make_ref()}
    pending = [{boundary, handler, context(state)} | state.pending]
    evaluate(body, current, [boundary | pipeline], %{state | pending: pending})
  end

  defp evaluate({:raise, filter}, current, pipeline, state) do
    evaluate(filter, current, [:raise_result | pipeline], state)
  end

  defp evaluate({:path, target}, current, pipeline, state) do
    origin =
      if is_list(current) or (is_map(current) and not is_struct(current, Object)), do: make_ref()

    evaluate(target, current, [{:path_result, state.path} | pipeline], %{
      state
      | path: {[], current, {:strict, origin}}
    })
  end

  defp evaluate({:getpath, path}, current, pipeline, state) do
    subexpression(path, current, [{:getpath_result, current} | pipeline], state)
  end

  defp evaluate({:setpath, path, value}, current, pipeline, state) do
    subexpression(value, current, [{:setpath_value, path, current} | pipeline], state)
  end

  defp evaluate({:delpaths, paths}, current, pipeline, state) do
    subexpression(paths, current, [{:delpaths_result, current} | pipeline], state)
  end

  defp evaluate({:recurse, step} = recurse, current, pipeline, state) do
    # Visit the current value before evaluating its children.
    emit(current, pipeline, defer(step, current, [recurse | pipeline], state))
  end

  defp evaluate({:array, filter}, current, pipeline, state) do
    collection = isolate(filter, current, [], state, context(state))
    {result, source} = collect_array(collection, [])
    state = %{state | source: source}

    case result do
      {:value, array} -> emit_changed(array, pipeline, state)
      {:error, error} -> handle_error(error, pipeline, state)
      source_failure -> {[source_failure], %{state | pending: []}}
    end
  end

  defp evaluate({:object, members}, current, pipeline, state) do
    build_object(members, %Object{}, current, pipeline, state)
  end

  defp evaluate({:negate, filter}, current, pipeline, state) do
    subexpression(filter, current, [:negate_result | pipeline], state)
  end

  defp evaluate({:binary, operator, left, right}, current, pipeline, state) do
    # jq evaluates the right filter first and runs the left filter for each result.
    subexpression(right, current, [{:right_operand, operator, left, current} | pipeline], state)
  end

  defp evaluate({:assignment, :assign, target, right}, current, pipeline, state) do
    subexpression(right, current, [{:assign_result, target, current} | pipeline], state)
  end

  defp evaluate({:assignment, :update, target, update}, current, pipeline, state) do
    run_assignment(target, current, {:update, update, context(state)}, pipeline, state)
  end

  defp evaluate({:assignment, {:compound, operator}, target, right}, current, pipeline, state) do
    continuation = {:compound_value, operator, target, current}
    evaluate(right, current, [continuation | pipeline], state)
  end

  defp evaluate(:inputs, current, pipeline, state) do
    read_input(
      state,
      fn value, state ->
        emit_changed(value, pipeline, defer(:inputs, current, pipeline, state))
      end,
      &advance/1
    )
  end

  defp evaluate(:input, _current, pipeline, state) do
    read_input(
      state,
      &emit_changed(&1, pipeline, &2),
      &handle_error(RuntimeError.from_value("break"), pipeline, &1)
    )
  end

  defp evaluate({:access, key}, current, pipeline, state),
    do: access_path(current, key, false, pipeline, state)

  defp evaluate({:index, container, key, optional?}, current, pipeline, state) do
    continuation = {:index_key, container, current, optional?}
    subexpression(key, current, [continuation | pipeline], state)
  end

  defp evaluate({:slice, first, last}, current, pipeline, state) do
    access_path(current, Path.slice_key(first, last), false, pipeline, state)
  end

  defp evaluate(:iterate, current, pipeline, state),
    do: iterate_path(current, false, pipeline, state)

  defp evaluate(:array_items, {[value], index}, pipeline, state),
    do: emit(value, pipeline, append_path(state, index, value))

  defp evaluate(:array_items, {[value | rest], index}, pipeline, state) do
    emit_item(value, index, :array_items, {rest, index + 1}, pipeline, state)
  end

  defp evaluate(:object_items, {iterator, 1}, pipeline, state) do
    {key, value, _rest} = :maps.next(iterator)
    emit(value, pipeline, append_path(state, key, value))
  end

  defp evaluate(:object_items, {iterator, remaining}, pipeline, state) do
    {key, value, rest} = :maps.next(iterator)
    emit_item(value, key, :object_items, {rest, remaining - 1}, pipeline, state)
  end

  defp evaluate(:constructed_items, {[key], fields}, pipeline, state) do
    value = Map.fetch!(fields, key)
    emit(value, pipeline, append_path(state, key, value))
  end

  defp evaluate(:constructed_items, {[key | rest], fields}, pipeline, state) do
    emit_item(Map.fetch!(fields, key), key, :constructed_items, {rest, fields}, pipeline, state)
  end

  defp evaluate({:optional_access, :iterate}, current, pipeline, state),
    do: iterate_path(current, true, pipeline, state)

  defp evaluate({:optional_access, {:access, key}}, current, pipeline, state),
    do: access_path(current, key, true, pipeline, state)

  defp evaluate({:optional_access, {:slice, first, last}}, current, pipeline, state),
    do: access_path(current, Path.slice_key(first, last), true, pipeline, state)

  defp evaluate({:optional, filter}, current, pipeline, state) do
    evaluate({:try, filter, :empty}, current, pipeline, state)
  end

  defp evaluate({:comma, []}, _current, _pipeline, state), do: advance(state)

  defp evaluate({:comma, [last]}, current, pipeline, state),
    do: evaluate(last, current, pipeline, state)

  defp evaluate({:comma, [first | rest]}, current, pipeline, state) do
    evaluate(first, current, pipeline, defer({:comma, rest}, current, pipeline, state))
  end

  defp evaluate({:pipe, left, right}, current, pipeline, state) do
    evaluate(left, current, [right | pipeline], state)
  end

  defp emit(value, [], state), do: {[{:value, value}], state}

  defp emit(code, [{:halt_code, current} | _pipeline], state) when is_numeric(code) do
    status = halt_status(Number.double(code))
    error = %{RuntimeError.from_value(current) | exit_status: status}
    stop({:halt_error, error}, state)
  end

  defp emit(_code, [{:halt_code, current} | pipeline], state) do
    handle_error(
      RuntimeError.invalid_type(current, "halt_error/1: number required"),
      pipeline,
      state
    )
  end

  defp emit(value, [{:restore_scope, scope} | pipeline], state) do
    emit(value, pipeline, %{state | scope: scope})
  end

  defp emit(value, [{:restore_path, path} | pipeline], state) do
    emit(value, pipeline, %{state | path: path})
  end

  defp emit(value, [{:path_result, outer_path} | pipeline], %{path: {keys, _, _}} = state) do
    if path_intact?(state.path, value) do
      emit_changed({:array, Enum.reverse(keys)}, pipeline, %{state | path: outer_path})
    else
      handle_error(RuntimeError.invalid_path(value, :result), pipeline, state)
    end
  end

  defp emit(path, [{:getpath_result, current} | pipeline], state) do
    case Path.get(current, path) do
      {:ok, value} -> emit(value, pipeline, track_getpath(state, current, path, value))
      {:error, error} -> handle_error(error, pipeline, state)
    end
  end

  defp emit(value, [{:setpath_value, path, current} | pipeline], state) do
    subexpression(path, current, [{:setpath_result, current, value} | pipeline], state)
  end

  defp emit(path, [{:setpath_result, current, value} | pipeline], state) do
    emit_path_edit(Path.set(current, path, value), path, pipeline, state)
  end

  defp emit(paths, [{:delpaths_result, current} | pipeline], state) do
    case Path.delete(current, paths) do
      {:ok, value, true} -> emit_changed(value, pipeline, state)
      {:ok, value, false} -> emit(value, pipeline, state)
      {:error, error} -> handle_error(error, pipeline, state)
    end
  end

  defp emit(value, [{:binding_result, slot, body, current, binding} | pipeline], state) do
    {origin, state} = finish_binding(binding, value, state)
    scope = put_in(state.scope, [:variables, slot], {value, origin})
    in_scope(body, current, pipeline, scope, state)
  end

  defp emit(item, [{:destructure_input, binding, body, current} | pipeline], state) do
    match_pattern(item, binding, {:body, body, current}, pipeline, state)
  end

  defp emit({:array, values}, [{:pattern_values, slots, next} | pipeline], state) do
    vars = Enum.zip_reduce(slots, values, state.scope.variables, &Map.put(&3, &1, {&2, nil}))
    run_pattern_body(next, %{state.scope | variables: vars}, pipeline, state)
  end

  defp emit(initial, [{:fold_initial, source, slot, update, mode, input} | pipeline], state) do
    {current, state} = fold_input(mode, input, state)
    id = make_ref()
    pending = [{id, {:fold_finish, initial, mode, pipeline, context(state)}} | state.pending]

    evaluate(source, current, [{:fold_item, id, slot, update, mode} | pipeline], %{
      state
      | pending: pending
    })
  end

  defp emit(item, [{:fold_item, id, slot, update, mode} | pipeline], state)
       when is_reference(slot) do
    scope = put_in(state.scope, [:variables, slot], {item, path_origin(state.path, item)})
    run_pattern_body({:fold, id, update, mode}, scope, pipeline, state)
  end

  defp emit(item, [{:fold_item, id, binding, update, mode} | pipeline], state) do
    match_pattern(item, binding, {:fold, id, update, mode}, pipeline, state)
  end

  defp emit(value, [{:fold_update, id, :reduce} | _pipeline], state) do
    {_previous, state} = replace_accumulator(state, id, value)
    advance(state)
  end

  defp emit(value, [{:fold_update, id, {:foreach, extract}} | pipeline], state) do
    {_previous, state} = replace_accumulator(state, id, value)
    evaluate(extract, value, pipeline, state)
  end

  defp emit(value, [{:assign_result, target, current} | pipeline], state) do
    run_assignment(target, current, {:assign, value}, pipeline, state)
  end

  defp emit(value, [{:compound_value, operator, target, current} | pipeline], state) do
    update = compound_update(operator, {:literal, value})
    run_assignment(target, current, {:update, update, context(state)}, pipeline, state)
  end

  defp emit(key, [{:index_key, container, input, optional?} | pipeline], state) do
    evaluate(container, input, [{:index_result, key, optional?} | pipeline], state)
  end

  defp emit(container, [{:index_result, key, optional?} | pipeline], state) do
    access_path(container, key, optional?, pipeline, state)
  end

  defp emit(pattern, [{:indices_result, current} | pipeline], state)
       when is_binary(current) and is_binary(pattern) do
    emit_changed(Value.string_indices(current, pattern), pipeline, state)
  end

  defp emit(pattern, [{:indices_result, current} | pipeline], state) do
    access_path(current, indices_key(current, pattern), false, pipeline, state)
  end

  defp emit(pattern, [{:contains_result, current} | pipeline], state) do
    emit_operation(Containment.check(current, pattern), pipeline, state)
  end

  defp emit(separator, [{:split_result, current} | pipeline], state) do
    emit_operation(Value.split(current, separator), pipeline, state)
  end

  defp emit("text", [{:format_result, current} | pipeline], state),
    do: evaluate(:tostring, current, pipeline, state)

  defp emit(name, [{:format_result, current} | pipeline], state),
    do: emit_operation(Format.run(name, current), pipeline, state)

  defp emit(
         value,
         [{:numeric_argument, remaining, arguments, operation, current} | pipeline],
         state
       ),
       do: numeric_arguments(remaining, [value | arguments], operation, current, pipeline, state)

  defp emit(pattern, [{:regex_split_pattern, flags, current} | pipeline], state) do
    subexpression(flags, current, [{:regex_split_flags, pattern, current} | pipeline], state)
  end

  defp emit(flags, [{:regex_split_flags, pattern, current} | pipeline], state) do
    case RegexEngine.split(current, pattern, flags) do
      {:ok, array, first_slice} ->
        state = prepare_navigation(state, current)

        if path_intact?(state.path, current),
          do: emit_changed(array, pipeline, state),
          else:
            handle_error(
              RuntimeError.invalid_path(current, {:index, first_slice}),
              pipeline,
              state
            )

      {:error, error} ->
        handle_error(error, pipeline, state)
    end
  end

  defp emit(test, [{:regex_testmode, pattern, flags, current} | pipeline], state) do
    next = {:regex_flags, pattern, current, test == true}
    subexpression(flags, current, [next | pipeline], state)
  end

  defp emit(flags, [{:regex_flags, pattern, current, test?} | pipeline], state) do
    next = {:regex_pattern, flags, current, test?}
    subexpression(pattern, current, [next | pipeline], state)
  end

  defp emit(pattern, [{:regex_pattern, flags, current, test?} | pipeline], state) do
    emit_operation(RegexEngine.run(current, pattern, flags, test?), pipeline, state)
  end

  defp emit(pattern, [{:time_format_result, mode, current} | pipeline], state) do
    emit_operation(Time.format(mode, current, pattern, state.time_zone), pipeline, state)
  end

  defp emit(target, [{:lookup_result, :bsearch, current} | pipeline], state),
    do: emit_operation(Ordering.search(current, target), pipeline, state)

  defp emit(pattern, [{:lookup_result, :strindices, current} | pipeline], state),
    do: emit_operation(Value.strindices(current, pattern), pipeline, state)

  defp emit(pattern, [{:string_predicate_result, name, current} | pipeline], state) do
    emit_operation(Value.string_predicate(name, current, pattern), pipeline, state)
  end

  defp emit(key, [{:has_result, current} | pipeline], state) do
    emit_operation(Value.has(current, key), pipeline, state)
  end

  defp emit(keys, [{:order_by_result, mode, current} | pipeline], state) do
    emit_order(mode, Ordering.order_by(mode, current, keys), pipeline, state)
  end

  defp emit(value, [{:truthiness_match, decisive} | pipeline], state) do
    if truthy?(value) == decisive, do: emit(decisive, pipeline, state), else: advance(state)
  end

  defp emit(depth, [{:flatten_depth, current} | pipeline], state) do
    if Comparison.compare(depth, 0) == :lt do
      handle_error(RuntimeError.from_value("flatten depth must not be negative"), pipeline, state)
    else
      flatten(current, depth, pipeline, state)
    end
  end

  defp emit(start, [{:range_start, stop, current, input_path} | pipeline], state) do
    {path, replaced?} = range_stop_path(state.path, input_path)
    evaluate(stop, current, [{:range_stop, start, replaced?} | pipeline], %{state | path: path})
  end

  defp emit(stop, [{:range_stop, start, replaced?} | pipeline], state)
       when is_numeric(start) and is_numeric(stop) do
    if replaced? do
      emit_changed(start, [{:range_continue, stop, :unit} | pipeline], state)
    else
      run_range(start, stop, :unit, pipeline, state)
    end
  end

  defp emit(_stop, [{:range_stop, _start, _replaced?} | pipeline], state) do
    handle_error(RuntimeError.from_value("Range bounds must be numeric"), pipeline, state)
  end

  defp emit(start, [{:stepped_start, stop, step, current} | pipeline], state) do
    subexpression(stop, current, [{:stepped_stop, start, step, current} | pipeline], state)
  end

  defp emit(stop, [{:stepped_stop, start, step, current} | pipeline], state) do
    subexpression(step, current, [{:stepped_step, start, stop} | pipeline], state)
  end

  defp emit(step, [{:stepped_step, start, stop} | pipeline], state) do
    case Comparison.compare(step, 0) do
      :gt -> run_range(start, stop, {:lt, step}, pipeline, state)
      :lt -> run_range(start, stop, {:gt, step}, pipeline, state)
      :eq -> advance(state)
    end
  end

  defp emit(value, [{:range_continue, stop, mode} | pipeline], state) do
    run_range(value, stop, mode, pipeline, state)
  end

  defp emit(count, [{:limit_count, generator, current} | pipeline], state) do
    case Comparison.compare(count, 0) do
      :gt ->
        id = make_ref()
        pending = [{id, {:limit_remaining, count}} | state.pending]
        evaluate(generator, current, [{:limit_item, id} | pipeline], %{state | pending: pending})

      :eq ->
        advance(state)

      :lt ->
        error = RuntimeError.from_value("limit doesn't support negative count")
        handle_error(error, pipeline, state)
    end
  end

  defp emit(value, [{:limit_item, id} | pipeline], state) do
    {^id, {:limit_remaining, count}} = List.keyfind(state.pending, id, 0)

    case Operators.binary(:subtract, count, 1) do
      {:ok, remaining} ->
        emit(value, pipeline, %{state | pending: limit_pending(state.pending, id, remaining)})

      {:error, error} ->
        handle_error(error, pipeline, state)
    end
  end

  defp emit(index, [{:nth_index, generator, current} | pipeline], state) do
    case Comparison.compare(index, 0) do
      :lt ->
        error = RuntimeError.from_value("nth doesn't support negative indices")
        handle_error(error, pipeline, state)

      :eq ->
        evaluate({:first, generator}, current, pipeline, state)

      :gt ->
        scan = isolate(generator, current, [], state, context(state))
        finish_search(nth_result(advance(scan), index), :empty, pipeline, state)
    end
  end

  defp emit(value, [{:handler_boundary, _} | pipeline], state), do: emit(value, pipeline, state)

  defp emit(value, [{:alternative_result, _id} | _pipeline], state) when value in [false, nil],
    do: advance(state)

  defp emit(value, [{:alternative_result, id} | pipeline], state) do
    # Once the left emits a truthy result, only its remaining branches may run.
    emit(value, pipeline, %{state | pending: List.keydelete(state.pending, id, 0)})
  end

  defp emit(value, [:raise_result | pipeline], state) do
    handle_error(RuntimeError.from_value(value), pipeline, state)
  end

  defp emit(value, [{:condition_result, on_true, on_false, current} | pipeline], state) do
    filter = if truthy?(value), do: on_true, else: on_false
    evaluate(filter, current, pipeline, state)
  end

  defp emit(value, [:negate_result | pipeline], state) do
    emit_operation(Operators.negate(value), pipeline, state)
  end

  defp emit(right, [{:right_operand, operator, left, current} | pipeline], state) do
    subexpression(left, current, [{:left_operand, operator, right} | pipeline], state)
  end

  defp emit(left, [{:left_operand, operator, right} | pipeline], state) do
    emit_operation(Operators.binary(operator, left, right), pipeline, state)
  end

  defp emit(key, [{:object_key, value, object, members, current} | pipeline], state) do
    field = {:object_value, key, object, members, current}
    value = if value == :shorthand, do: {:access, key}, else: value
    subexpression(value, current, [field | pipeline], state)
  end

  defp emit(value, [{:object_value, key, object, members, current} | pipeline], state)
       when is_binary(key) do
    build_object(members, Object.put(object, key, value), current, pipeline, state)
  end

  defp emit(_value, [{:object_value, key, _object, _members, _current} | pipeline], state) do
    handle_error(RuntimeError.invalid_object_key(key), pipeline, state)
  end

  defp emit(value, [filter | pipeline], state) do
    evaluate(filter, value, pipeline, state)
  end

  defp emit_operation({:ok, value}, pipeline, state), do: emit_changed(value, pipeline, state)
  defp emit_operation({:error, error}, pipeline, state), do: handle_error(error, pipeline, state)

  defp numeric_arguments([], arguments, operation, _current, pipeline, state),
    do: emit_operation(Numeric.run(operation, arguments), pipeline, state)

  defp numeric_arguments([filter | remaining], arguments, operation, current, pipeline, state) do
    next = {:numeric_argument, remaining, arguments, operation, current}
    subexpression(filter, current, [next | pipeline], state)
  end

  defp flatten(current, depth, pipeline, state) do
    state = prepare_navigation(state, current)

    if path_intact?(state.path, current) do
      emit_operation(Flatten.run(current, depth), pipeline, state)
    else
      handle_error(RuntimeError.invalid_path(current, :iterate), pipeline, state)
    end
  end

  defp run_range(current, stop, mode, pipeline, state) do
    if range_finished?(current, stop, mode) do
      advance(state)
    else
      emit(current, pipeline, defer(:range_next, {current, stop, mode}, pipeline, state))
    end
  end

  defp range_finished?(current, stop, :unit), do: Number.double_gte?(current, stop)

  defp range_finished?(current, stop, {direction, _step}),
    do: Comparison.compare(current, stop) != direction

  defp range_step(:unit), do: 1
  defp range_step({_direction, step}), do: step

  # Replacing the start value does not replace the original input passed to the end filter.
  defp range_stop_path({keys, :replaced, mode}, {keys, expected, mode} = path)
       when expected != :replaced,
       do: {path, true}

  defp range_stop_path(path, _input_path), do: {path, false}

  defp limit_pending(pending, id, remaining) do
    if Comparison.compare(remaining, 0) == :gt do
      List.keyreplace(pending, id, 0, {id, {:limit_remaining, remaining}})
    else
      # Drop only the generator's alternatives. Count branches and callers remain pending.
      [{^id, _frame} | rest] = Enum.drop_while(pending, &(not match?({^id, _}, &1)))
      rest
    end
  end

  # Extrema return an existing value from the array and can preserve its path identity.
  defp emit_order(mode, {:ok, value}, pipeline, %{path: {_, expected, _}} = state)
       when mode in [:min, :max] and value === expected and
              (is_binary(value) or is_list(value) or is_map(value) or
                 (is_tuple(value) and elem(value, 0) in [:array, :decimal])) do
    if :erts_debug.same(value, expected),
      do: emit(value, pipeline, state),
      else: emit_changed(value, pipeline, state)
  end

  defp emit_order(mode, {:ok, value}, pipeline, state) when mode in [:min, :max],
    do: emit(value, pipeline, state)

  defp emit_order(_mode, result, pipeline, state), do: emit_operation(result, pipeline, state)

  defp emit_path_edit({:ok, value}, path, pipeline, state) when path in [[], {:array, []}],
    do: emit(value, pipeline, state)

  defp emit_path_edit(result, _path, pipeline, state), do: emit_operation(result, pipeline, state)

  defp truthy?(value), do: value not in [false, nil]

  defp nth_result({[{:value, _}], scan} = result, index) do
    case Operators.binary(:subtract, index, 1) do
      {:ok, remaining} ->
        if Comparison.compare(remaining, 0) == :lt,
          do: result,
          else: nth_result(advance(scan), remaining)

      {:error, error} ->
        {[{:error, error}], scan}
    end
  end

  defp nth_result(result, _index), do: result

  defp last_result({[{:value, _}] = output, scan}, _previous, path) do
    last_result(advance(scan), {output, last_path(path, scan.path)}, path)
  end

  defp last_result({:halt, scan}, {output, path}, _path), do: {output, %{scan | path: path}}
  defp last_result(result, _previous, _path), do: result

  # Exhausting the generator restores the caller's path.
  defp last_path({keys, _, mode}, {keys, :replaced, mode} = path), do: path
  defp last_path(path, _scan_path), do: path

  defp finish_search({:halt, scan}, on_empty, pipeline, state) do
    evaluate(on_empty, nil, pipeline, %{state | source: scan.source})
  end

  defp finish_search({[{:value, result}], scan}, _on_empty, pipeline, state) do
    emit(result, pipeline, %{state | source: scan.source, path: scan.path})
  end

  defp finish_search({[{:error, error}], scan}, _on_empty, pipeline, state) do
    handle_error(error, pipeline, %{state | source: scan.source})
  end

  defp finish_search({[source_failure], scan}, _on_empty, _pipeline, state),
    do: {[source_failure], %{state | source: scan.source, pending: []}}

  defp isolate(filter, current, pipeline, state),
    do: isolate(filter, current, pipeline, state, {state.scope, nil})

  defp isolate(filter, current, pipeline, state, context) do
    %{state | pending: [{filter, current, pipeline, context}], each_input?: false}
  end

  # Predicates and computed keys can navigate without adding steps to the enclosing path.
  defp subexpression(filter, current, pipeline, %{path: nil} = state),
    do: evaluate(filter, current, pipeline, state)

  defp subexpression(filter, current, pipeline, state) do
    evaluate(filter, current, [{:restore_path, state.path} | pipeline], %{state | path: nil})
  end

  defp match_pattern(item, {[matcher], slots}, next, pipeline, state) do
    evaluate({:pattern_match, matcher, slots, next}, item, pipeline, state)
  end

  defp match_pattern(item, {[matcher | rest], slots}, next, pipeline, state) do
    body = {:pattern_match, matcher, slots, next}
    handler = {:pattern_fallback, item, {rest, slots}, next}
    evaluate({:try, body, handler}, item, pipeline, state)
  end

  defp run_pattern_body({:body, body, current}, scope, pipeline, state),
    do: in_scope(body, current, pipeline, scope, state)

  defp run_pattern_body({:fold, id, update, mode}, scope, pipeline, state) do
    # jq moves the accumulator into UPDATE. An empty update leaves it null.
    {accumulator, state} = replace_accumulator(state, id, nil)
    continuation = [{:fold_update, id, mode} | restore_scope(pipeline, state.scope)]
    evaluate(update, accumulator, continuation, %{state | scope: scope})
  end

  defp emit_changed(value, pipeline, %{path: {keys, expected, mode}} = state)
       when value === expected and value not in [nil, true, false] do
    emit(value, pipeline, %{state | path: {keys, :replaced, mode}})
  end

  defp emit_changed(value, pipeline, state), do: emit(value, pipeline, state)

  defp path_intact?(nil, _value), do: true
  defp path_intact?({_keys, expected, _mode}, value), do: expected === value

  defp finish_binding(:ordinary, _value, state), do: {nil, state}

  defp finish_binding({:capture, path}, value, state),
    do: {path_origin(state.path, value), %{state | path: path}}

  defp path_origin({keys, expected, {_, id}}, value) when expected === value and is_reference(id),
    do: {id, keys}

  defp path_origin(_path, _value), do: nil

  defp emit_binding_value(
         value,
         {id, origin},
         pipeline,
         %{path: {keys, expected, {_, id}}} = state
       )
       when value === expected and value not in [nil, true, false] do
    # Equal values read from separate locations in the input are distinct jq values.
    if separate_locations?(Enum.reverse(origin), Enum.reverse(keys)) do
      emit_changed(value, pipeline, state)
    else
      emit(value, pipeline, state)
    end
  end

  defp emit_binding_value(value, _origin, pipeline, state), do: emit(value, pipeline, state)

  defp separate_locations?([key | left], [key | right]), do: separate_locations?(left, right)

  defp separate_locations?([left | _], [right | _])
       when (is_binary(left) and is_binary(right)) or
              (is_integer(left) and left >= 0 and is_integer(right) and right >= 0),
       do: true

  defp separate_locations?(_left, _right), do: false

  defp prepare_navigation(%{path: {_, expected, {:binding, _}}} = state, value)
       when expected !== value,
       do: %{state | path: nil}

  defp prepare_navigation(state, _value), do: state

  defp indices_key(current, pattern) do
    if Value.type(current) == "array" and Value.type(pattern) != "array",
      do: {:array, [pattern]},
      else: pattern
  end

  defp access_path(current, key, optional?, pipeline, state) do
    state = prepare_navigation(state, current)

    if path_intact?(state.path, current) do
      case Path.access(current, key) do
        {:ok, value} -> emit(value, pipeline, append_path(state, key, value))
        {:error, _} when optional? -> advance(state)
        {:error, error} -> handle_error(error, pipeline, state)
      end
    else
      handle_error(RuntimeError.invalid_path(current, {:index, key}), pipeline, state)
    end
  end

  defp iterate_path(current, optional?, pipeline, state) do
    state = prepare_navigation(state, current)

    if path_intact?(state.path, current) do
      iterate(current, optional?, pipeline, state)
    else
      handle_error(RuntimeError.invalid_path(current, :iterate), pipeline, state)
    end
  end

  defp iterate([], _optional?, _pipeline, state), do: advance(state)

  defp iterate(array, _optional?, pipeline, state) when is_list(array),
    do: evaluate(:array_items, {array, 0}, pipeline, state)

  defp iterate({:array, items}, optional?, pipeline, state),
    do: iterate(items, optional?, pipeline, state)

  defp iterate(%Object{reverse_keys: []}, _optional?, _pipeline, state), do: advance(state)

  defp iterate(%Object{fields: fields} = object, _optional?, pipeline, state),
    do: evaluate(:constructed_items, {Object.keys(object), fields}, pipeline, state)

  defp iterate(object, _optional?, _pipeline, state)
       when is_map(object) and map_size(object) == 0,
       do: advance(state)

  defp iterate(object, _optional?, pipeline, state) when is_map(object) do
    evaluate(:object_items, {:maps.iterator(object), map_size(object)}, pipeline, state)
  end

  defp iterate(_value, true, _pipeline, state), do: advance(state)

  defp iterate(value, false, pipeline, state),
    do: handle_error(RuntimeError.invalid_iteration(value), pipeline, state)

  defp append_path(%{path: nil} = state, _key, _value), do: state

  defp append_path(%{path: {keys, _, mode}} = state, key, value),
    do: %{state | path: {[key | keys], value, mode}}

  defp track_getpath(state, current, {:array, keys}, value),
    do: track_getpath(state, current, keys, value)

  defp track_getpath(%{path: {keys, expected, mode}} = state, current, added, value)
       when expected === current do
    %{state | path: {Enum.reverse(added, keys), value, mode}}
  end

  defp track_getpath(state, _current, _path, _value), do: state

  defp compound_update(:alternative, right), do: {:alternative, :identity, right}
  defp compound_update(operator, right), do: {:binary, operator, :identity, right}

  defp run_assignment(target, current, operation, pipeline, state) do
    paths = isolate({:path, target}, current, [], state)

    case assign_paths(paths, current, operation, []) do
      {{:ok, root, deletions}, source} ->
        finish_assignment(root, deletions, operation, pipeline, %{state | source: source})

      {{:error, error}, source} ->
        handle_error(error, pipeline, %{state | source: source})

      {source_failure, source} ->
        {[source_failure], %{state | source: source, pending: []}}
    end
  end

  defp finish_assignment(
         root,
         deletions,
         {:update, _, _},
         pipeline,
         %{path: {_, _, {:strict, _}}} = state
       ) do
    # jq reads slot 0 of its update state before applying its deferred deletions.
    pair = {:array, [root, {:array, Enum.reverse(deletions)}]}
    handle_error(RuntimeError.invalid_path(pair, {:index, 0}), pipeline, state)
  end

  defp finish_assignment(root, deletions, _operation, pipeline, state) do
    # Keep array positions stable until every update has run.
    case Path.delete(root, deletions) do
      {:ok, value, _changed?} -> emit(value, pipeline, state)
      {:error, error} -> handle_error(error, pipeline, state)
    end
  end

  defp assign_paths(paths, root, operation, deletions) do
    case advance(paths) do
      {:halt, paths} ->
        {{:ok, root, deletions}, paths.source}

      {[{:value, path}], paths} ->
        case assign_path(root, path, operation, deletions, paths) do
          {{:ok, root, deletions}, source} ->
            assign_paths(%{paths | source: source}, root, operation, deletions)

          failure ->
            failure
        end

      {[error], paths} ->
        {error, paths.source}
    end
  end

  defp assign_path(root, path, {:assign, value}, deletions, state) do
    set_assignment(root, path, value, deletions, state.source)
  end

  defp assign_path(root, path, {:update, update, context}, deletions, state) do
    case Path.get(root, path) do
      {:ok, current} ->
        # Take the first update result and keep the shared cursor for the next path.
        update
        |> isolate(current, [], state, context)
        |> advance()
        |> finish_update(root, path, deletions)

      {:error, _} = error ->
        {error, state.source}
    end
  end

  defp finish_update({:halt, state}, root, path, deletions),
    do: {{:ok, root, [path | deletions]}, state.source}

  defp finish_update({[{:value, value}], state}, root, path, deletions),
    do: set_assignment(root, path, value, deletions, state.source)

  defp finish_update({[error], state}, _root, _path, _deletions), do: {error, state.source}

  defp set_assignment(root, path, value, deletions, source) do
    case Path.set(root, path, value) do
      {:ok, root} -> {{:ok, root, deletions}, source}
      {:error, _} = error -> {error, source}
    end
  end

  defp in_scope(filter, current, pipeline, scope, state) do
    evaluate(filter, current, restore_scope(pipeline, state.scope), %{state | scope: scope})
  end

  # In a tail position the existing restoration already points to the caller.
  defp restore_scope([{:restore_scope, _} | _] = pipeline, _scope), do: pipeline
  defp restore_scope(pipeline, scope), do: [{:restore_scope, scope} | pipeline]

  defp call({:argument, filter, scope}, _id, [], current, pipeline, state) do
    in_scope(filter, current, pipeline, scope, state)
  end

  defp call({:definition, params, body, scope} = closure, id, arguments, current, pipeline, state) do
    functions =
      Enum.zip_reduce(params, arguments, Map.put(scope.functions, id, closure), fn slot,
                                                                                   arg,
                                                                                   acc ->
        Map.put(acc, slot, {:argument, arg, state.scope})
      end)

    in_scope(body, current, pipeline, %{scope | functions: functions}, state)
  end

  defp collect_array(state, items) do
    case advance(state) do
      {:halt, state} -> {{:value, {:array, Enum.reverse(items)}}, state.source}
      {[{:value, value}], state} -> collect_array(state, [value | items])
      {[error], state} -> {error, state.source}
    end
  end

  defp build_object([], object, _current, pipeline, state),
    do: emit_changed(object, pipeline, state)

  defp build_object([{key, value} | members], object, current, pipeline, state) do
    field = {:object_key, value, object, members, current}
    subexpression(key, current, [field | pipeline], state)
  end

  defp emit_item(value, key, filter, cursor, pipeline, state) do
    state = defer(filter, cursor, pipeline, state)
    emit(value, pipeline, append_path(state, key, value))
  end

  defp fold_input(:reduce, id, state) do
    # jq moves the original input into the first generator run of a reduce.
    {^id, {:reduce_input, current}} = List.keyfind(state.pending, id, 0)
    pending = List.keyreplace(state.pending, id, 0, {id, {:reduce_input, nil}})
    {current, %{state | pending: pending}}
  end

  defp fold_input({:foreach, _}, current, state), do: {current, state}

  defp replace_accumulator(state, id, value) do
    {^id, {:fold_finish, previous, mode, pipeline, scope}} = List.keyfind(state.pending, id, 0)
    frame = {id, {:fold_finish, value, mode, pipeline, scope}}
    {previous, %{state | pending: List.keyreplace(state.pending, id, 0, frame)}}
  end

  defp handle_error(error, pipeline, state) do
    # Only boundaries in the current continuation protect the failing filter.
    case Enum.drop_while(pipeline, &(not match?({:handler_boundary, _}, &1))) do
      [] ->
        {[{:error, error}], %{state | pending: []}}

      [boundary | pipeline] ->
        [{^boundary, handler, context} | pending] =
          Enum.drop_while(state.pending, &(not match?({^boundary, _, _}, &1)))

        evaluate(
          handler,
          RuntimeError.catch_value(error),
          pipeline,
          resume(state, pending, context)
        )
    end
  end

  defp read_input(%{source: :done} = state, _on_value, on_end), do: on_end.(state)

  defp read_input(state, on_value, on_end) do
    case pull(state.source) do
      {:suspended, {:value, value}, next} ->
        consume_input(value, {:suspended, next}, on_value, state)

      {tag, {:value, value}} when tag in [:done, :halted] ->
        consume_input(value, :done, on_value, state)

      {tag, :unread} when tag in [:done, :halted] ->
        on_end.(%{state | source: :done})

      {:source_failure, kind, reason, stack} ->
        {[{:source_failure, kind, reason, stack}], %{state | source: :done, pending: []}}
    end
  end

  defp consume_input(value, source, on_value, state) do
    :atomics.add(state.counters, 2, 1)
    on_value.(value, %{state | source: source})
  end

  defp halt_status(code) when is_float(code) and code >= -2_147_483_648 and code < 2_147_483_648,
    do: trunc(code)

  defp halt_status(_code), do: -2_147_483_648

  defp stop(event, state), do: {[event], %{state | source: {:stopped, state.source}, pending: []}}

  # The suspended reduction is shared by top-level inputs and inputs inside a filter.
  # A bounded stream can halt with its final value in the accumulator.
  # If pulling raises, the source has already unwound its own resources.
  defp pull(source) do
    case source do
      {:unopened, values} ->
        Enumerable.reduce(values, {:cont, :unread}, fn value, _acc ->
          {:suspend, {:value, value}}
        end)

      {:suspended, next} ->
        next.({:cont, :unread})
    end
  catch
    kind, reason -> {:source_failure, kind, reason, __STACKTRACE__}
  end

  defp close(%{source: {:stopped, source}} = state), do: close(%{state | source: source})
  defp close(%{source: {:suspended, next}}), do: next.({:halt, :unread})
  defp close(_state), do: :ok

  defp output(:halt, _on_error), do: []
  defp output({:halt_error, error}, on_error), do: output({:error, error}, on_error)
  defp output({:value, value}, _on_error), do: [to_value(value)]
  defp output({:error, error}, :emit), do: [{:error, external_error(error)}]
  defp output({:error, error}, :raise), do: raise(external_error(error))

  defp output({:source_failure, kind, reason, stack}, _on_error),
    do: :erlang.raise(kind, reason, stack)

  defp external_error(%RuntimeError{payload: {:value, value}} = error) do
    %{error | payload: {:value, to_value(value)}}
  end

  defp external_error(error), do: error

  defp to_value(%Object{fields: fields}) do
    Map.new(fields, fn {key, value} -> {key, to_value(value)} end)
  end

  defp to_value({:array, items}), do: Enum.map(items, &to_value/1)
  defp to_value({:number, value}), do: Number.to_value(value)
  defp to_value({:decimal, _, _, _, _} = value), do: value |> Decimal.value() |> Number.to_value()
  defp to_value(value), do: value
end
