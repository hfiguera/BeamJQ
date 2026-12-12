defmodule BeamJQ.Evaluator do
  @moduledoc false

  import BeamJQ.Evaluator.Bindings, only: [restore_scope: 2]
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

  alias BeamJQ.Evaluator.{
    Add,
    ArrayCollector,
    ArrayIndex,
    ArrayUpdate,
    Assignment,
    Bindings,
    Core,
    Entries,
    ErrorHandler,
    Fold,
    Input,
    Limit,
    Navigation,
    Projection,
    PublicArray,
    Search
  }

  @empty_scope %{variables: %{}, functions: %{}}

  defguardp is_array(value)
            when is_list(value) or
                   (is_tuple(value) and tuple_size(value) == 2 and elem(value, 0) == :array)

  # range(length) supplies an integer zero, range(0; length) a decimal literal.
  defguardp starts_at_zero(start)
            when start === 0 or start === {:decimal, "0", 0, false, 0}

  @spec stream(Program.t(), Enumerable.t(), boolean(), :emit | :raise, keyword()) ::
          Enumerable.t()
  def stream(program, values, null_input, on_error, options) do
    filter = Program.filter(program)

    case projection(filter, null_input, :public) do
      :fallback ->
        filter = if null_input, do: filter, else: PublicArray.prepare(filter, &to_value/1)
        outputs(evaluate_stream(filter, values, null_input, options), on_error)

      project when is_list(values) or is_struct(values, Range) ->
        fn acc, reduce ->
          Input.reduce(values, acc, &project_one(project.(&1), &2, reduce, on_error))
        end

      project ->
        outputs(Input.project(values, project), on_error)
    end
  end

  @compile {:inline, project_one: 4}
  defp project_one({:ok, value}, acc, reduce, _on_error), do: reduce.(to_value(value), acc)
  defp project_one(:skip, acc, _reduce, _on_error), do: {:cont, acc}

  defp project_one({:error, _} = error, acc, reduce, on_error),
    do: reduce.(output(error, on_error), acc)

  defp outputs(events, on_error) do
    # Each event produces at most one public result. Convert it in the
    # consumer so a raised error closes the cursor *after* the latest read.
    fn acc, reduce ->
      Enumerable.reduce(events, acc, fn
        :halt, acc -> {:cont, acc}
        event, acc -> reduce.(output(event, on_error), acc)
      end)
    end
  end

  @spec events(Program.t(), Enumerable.t(), boolean(), keyword()) :: Enumerable.t()
  def events(program, values, null_input, options) do
    filter = Program.filter(program)

    case projection(filter, null_input, :internal) do
      :fallback -> evaluate_stream(filter, values, null_input, options)
      project -> Input.project(values, project)
    end
  end

  # Only a complete public to_entries program can omit ordered objects.
  defp projection({:to_entries, _}, false, :public), do: &Entries.public/1

  # At the stream root these forms each emit every source value once.
  # Keep inputs inside any larger expression on the shared cursor.
  defp projection({:comma, [:identity, :inputs]}, false, _), do: Projection.rows(:identity)
  defp projection(:inputs, true, _), do: Projection.rows(:identity)
  defp projection(_filter, true, _), do: :fallback
  defp projection(filter, false, _), do: Projection.rows(filter)

  defp evaluate_stream(filter, values, null_input, options) do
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
      &Input.close(&1.source)
    )
  end

  defp advance(%{source: {:stopped, _}} = state), do: {:halt, state}
  defp advance(%{pending: [], each_input?: false} = state), do: {:halt, state}

  defp advance(%{pending: []} = state), do: read_input(state, :top_level)

  # After each successful read the inputs frame is still the next request.
  # Retain the current tail, which may contain updated fold or limit frames.
  defp advance(%{pending: [{:inputs, _, _, _} | _] = pending} = state),
    do: read_input(state, {:inputs, pending})

  defp advance(%{pending: [{:array_items, {items, index}, pipeline, context} | pending]} = state),
    do: array_item(items, index, pipeline, pending, context, state)

  defp advance(%{pending: [{{:handler_boundary, _}, _handler, _context} | pending]} = state) do
    advance(%{state | pending: pending})
  end

  defp advance(%{pending: [{_id, {frame, _value}} | pending]} = state)
       when frame in [:reduce_input, :limit_remaining] do
    advance(%{state | pending: pending})
  end

  defp advance(%{pending: [{_id, {:add_finish, sum, pipeline, context}} | pending]} = state) do
    emit(Add.finish(sum), pipeline, resume(state, pending, context))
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

  defp evaluate({:public_array, plan, fallback}, current, [], state) do
    case PublicArray.run(plan, current) do
      :fallback -> evaluate(fallback, current, [], state)
      result -> emit_operation(result, [], state)
    end
  end

  defp evaluate(filter, current, pipeline, state)
       when filter in [:identity, :empty, :input, :inputs, :not, :truthy, :halt],
       do: evaluate_core(filter, current, pipeline, state)

  defp evaluate({tag, _} = filter, current, pipeline, state) when tag in [:literal, :comma],
    do: evaluate_core(filter, current, pipeline, state)

  defp evaluate({:pipe, _, _} = filter, current, pipeline, state),
    do: evaluate_core(filter, current, pipeline, state)

  defp evaluate(:new_label, _current, pipeline, state) do
    # Isolated collectors share the counter with the stream that created them.
    number = :atomics.add_get(state.counters, 1, 1) - 1
    emit_changed(Object.put(%Object{}, "__jq", {:number, number}), pipeline, state)
  end

  defp evaluate(metadata, _current, pipeline, state)
       when metadata in [:input_filename, :input_line_number] do
    count = :atomics.get(state.counters, 2)
    value = Core.input_metadata(metadata, state.input_filename, count, state.source)
    emit_changed(value, pipeline, state)
  end

  defp evaluate({:report, channel}, current, pipeline, state) do
    case Core.report_action(Map.fetch!(state.callbacks, channel), current) do
      {:emit, value} ->
        emit(value, pipeline, state)

      {:report, callback, value} ->
        callback.(to_value(value))
        emit(value, pipeline, state)
    end
  end

  defp evaluate({:halt_error, code}, current, pipeline, state) do
    subexpression(code, current, [{:halt_code, current} | pipeline], state)
  end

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
    case Ordering.project(mode, current, keys) do
      :fallback ->
        subexpression(keys, current, [{:order_by_result, mode, current} | pipeline], state)

      result ->
        emit_order(mode, result, pipeline, state)
    end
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

    finish_search(advance(scan), Core.quantifier_default(decisive), pipeline, state)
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
    emit_operation(
      Core.range_successor(current, mode),
      [{:range_continue, stop, mode} | pipeline],
      state
    )
  end

  defp evaluate({:limit, count, generator}, current, pipeline, state) do
    subexpression(count, current, [{:limit_count, generator, current} | pipeline], state)
  end

  defp evaluate({:first, generator}, current, pipeline, state) do
    scan = isolate(generator, current, [], state, context(state))
    finish_search(Search.first(&advance/1, scan), :empty, pipeline, state)
  end

  defp evaluate({:last, generator}, current, pipeline, state) do
    scan = isolate(generator, current, [], state, context(state))
    finish_search(Search.last(&advance/1, scan, state.path), :empty, pipeline, state)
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

  defp evaluate({:prepared_regex, prepared, test?}, current, pipeline, state) do
    emit_operation(RegexEngine.run(current, prepared, test?), pipeline, state)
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
    {value, origin} = Bindings.fetch(state.scope.variables, slot)
    emit_binding_value(value, origin, pipeline, state)
  end

  # A complete range whose only use is reading this array can stream its
  # elements directly. Tracked paths still evaluate the original selectors.
  defp evaluate(
         {:bind, slot, {:range, {:literal, start}, :length},
          {:index, :identity, {:variable, slot}, _optional?}},
         current,
         pipeline,
         %{path: nil} = state
       )
       when is_array(current) and starts_at_zero(start),
       do: iterate(current, false, pipeline, state)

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
    subexpression(
      source,
      current,
      Bindings.source_continuation(slot, body, current, pipeline),
      state
    )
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

  # Only .[] on a materialized array has no generator effects. Other add/1
  # sources stay on the ordinary pipeline so errors stop reads at the same point.
  defp evaluate(
         {:fold, source, slot, {:literal, nil}, {:binary, :add, :identity, {:variable, slot}},
          :reduce},
         current,
         pipeline,
         %{path: nil} = state
       )
       when is_reference(slot) do
    if source == :iterate and is_array(current) do
      emit_operation(Add.array_sum(current), pipeline, state)
    else
      id = make_ref()
      pending = [{id, {:add_finish, nil, pipeline, context(state)}} | state.pending]
      evaluate(source, current, [{:add_item, id} | pipeline], %{state | pending: pending})
    end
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

  defp evaluate({:conditional, _, _, _} = filter, current, pipeline, state),
    do: evaluate_core(filter, current, pipeline, state)

  defp evaluate({:alternative, left, right}, current, pipeline, state) do
    {continuation, pending} =
      Core.schedule_alternative(
        make_ref(),
        right,
        current,
        pipeline,
        state.pending,
        context(state)
      )

    evaluate(left, current, continuation, %{state | pending: pending})
  end

  defp evaluate({:try, body, handler}, current, pipeline, state) do
    {continuation, pending} =
      ErrorHandler.install(make_ref(), handler, pipeline, state.pending, context(state))

    evaluate(body, current, continuation, %{state | pending: pending})
  end

  defp evaluate({:raise, _filter} = filter, current, pipeline, state),
    do: evaluate_core(filter, current, pipeline, state)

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

  defp evaluate({:recurse, step}, current, pipeline, state) do
    {value, pending} =
      Core.schedule_recursion(step, current, pipeline, state.pending, context(state))

    emit(value, pipeline, %{state | pending: pending})
  end

  defp evaluate({:to_entries, _}, current, pipeline, %{path: nil} = state),
    do: emit_operation(Entries.run(current), pipeline, state)

  defp evaluate({:to_entries, fallback}, current, pipeline, state),
    do: evaluate(fallback, current, pipeline, state)

  defp evaluate({:reverse_array, fallback}, current, pipeline, state) do
    case Value.reverse_array(current) do
      {:ok, reversed} -> emit_changed(reversed, pipeline, state)
      :fallback -> evaluate(fallback, current, pipeline, state)
    end
  end

  defp evaluate(
         {:array, {:pipe, :iterate, body} = filter},
         current,
         pipeline,
         %{path: nil} = state
       )
       when is_array(current) do
    case Projection.rows(body) do
      :fallback -> collect_array(filter, current, pipeline, state)
      project -> emit_operation(Projection.map(current, project), pipeline, state)
    end
  end

  # A single field read before iteration cannot branch or consume input.
  # Reuse the same array collector, including its fallback for non-arrays.
  defp evaluate(
         {:array, {:pipe, {:pipe, {:access, key}, :iterate}, body}},
         current,
         pipeline,
         %{path: nil} = state
       )
       when is_binary(key) do
    case Path.access(current, key) do
      {:ok, items} -> evaluate({:array, {:pipe, :iterate, body}}, items, pipeline, state)
      {:error, error} -> handle_error(error, pipeline, state)
    end
  end

  defp evaluate({:array, filter}, current, pipeline, state),
    do: collect_array(filter, current, pipeline, state)

  defp evaluate({:object, members}, current, pipeline, state) do
    build_object(members, %Object{}, current, pipeline, state)
  end

  defp evaluate({:negate, filter}, current, pipeline, state) do
    subexpression(filter, current, [:negate_result | pipeline], state)
  end

  # Neither operand can branch or consume input. Keep the usual operator
  # and emit path, including errors and path replacement checks.
  defp evaluate({:binary, operator, :identity, {:literal, right}}, current, pipeline, state),
    do: emit_operation(Operators.binary(operator, current, right), pipeline, state)

  defp evaluate({:binary, operator, left, right}, current, pipeline, state) do
    # jq evaluates the right filter first and runs the left filter for each result.
    continuation = Core.binary_right_frame(operator, left, current)
    subexpression(right, current, [continuation | pipeline], state)
  end

  defp evaluate({:assignment, :assign, target, right}, current, pipeline, state) do
    subexpression(right, current, [{:assign_result, target, current} | pipeline], state)
  end

  defp evaluate({:assignment, :update, target, update}, current, pipeline, state) do
    run_assignment(target, current, {:update, update, context(state)}, pipeline, state)
  end

  defp evaluate({:assignment, {:compound, operator}, target, right}, current, pipeline, state) do
    continuation = Core.compound_frame(operator, target, current)
    evaluate(right, current, [continuation | pipeline], state)
  end

  defp evaluate({:access, key}, current, pipeline, %{path: nil} = state) when is_binary(key),
    do: emit_operation(Path.access(current, key), pipeline, state)

  defp evaluate({:access, key}, current, pipeline, state),
    do: access_path(current, key, false, pipeline, state)

  defp evaluate(
         {:index, :identity, {:range, {:literal, start}, :length}, _optional?},
         current,
         pipeline,
         %{path: nil} = state
       )
       when is_array(current) and starts_at_zero(start),
       do: iterate(current, false, pipeline, state)

  defp evaluate({:index, container, key, optional?}, current, pipeline, state) do
    continuation = {:index_key, container, current, optional?}
    subexpression(key, current, [continuation | pipeline], state)
  end

  defp evaluate({:slice, first, last}, current, pipeline, state) do
    access_path(current, Path.slice_key(first, last), false, pipeline, state)
  end

  defp evaluate(:iterate, current, pipeline, state),
    do: iterate_path(current, false, pipeline, state)

  defp evaluate(:object_items, {iterator, 1}, pipeline, state) do
    {key, value, _rest} = :maps.next(iterator)
    emit(value, pipeline, append_path(state, key, value))
  end

  defp evaluate(:object_items, {iterator, remaining}, pipeline, state) do
    {key, value, rest} = :maps.next(iterator)
    emit_item(value, key, :object_items, {rest, remaining - 1}, pipeline, state)
  end

  defp evaluate(:constructed_items, {keys, fields}, pipeline, state) do
    {key, value, pending} =
      Core.object_item(keys, fields, pipeline, state.pending, context(state))

    emit(value, pipeline, append_path(%{state | pending: pending}, key, value))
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

  defp evaluate_core(filter, current, pipeline, state) do
    case Core.step(filter, current, pipeline, state.pending, context(state)) do
      {:emit, value} ->
        emit(value, pipeline, state)

      {:emit_changed, value} ->
        emit_changed(value, pipeline, state)

      :advance ->
        advance(state)

      :halt ->
        Core.stop(:halt, state)

      {:read_input, eof} ->
        read_input(state, {:input, pipeline, eof})

      {:read_inputs, pending} ->
        read_input(state, {:inputs, pending})

      {:subexpression, next, input, continuation} ->
        subexpression(next, input, continuation, state)

      {:evaluate, next, input, continuation, pending} ->
        evaluate(next, input, continuation, with_pending(state, pending))
    end
  end

  # Pipes and conditional branches pass the same stack back. Never walk
  # pending filters or their captured inputs to compare two different stacks.
  @compile {:inline, with_pending: 2}
  defp with_pending(state, pending) do
    if :erts_debug.same(state.pending, pending), do: state, else: %{state | pending: pending}
  end

  defp emit(value, [], state), do: {[{:value, value}], state}

  defp emit(code, [{:halt_code, current} | _pipeline], state) when is_numeric(code) do
    status = halt_status(Number.double(code))
    Core.stop_with_error(RuntimeError.from_value(current), status, state)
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
    if Navigation.path_intact?(state.path, value) do
      emit_changed({:array, :lists.reverse(keys, [])}, pipeline, %{state | path: outer_path})
    else
      handle_error(RuntimeError.invalid_path(value, :result), pipeline, state)
    end
  end

  defp emit(path, [{:getpath_result, current} | pipeline], state) do
    case Path.get(current, path) do
      {:ok, value} ->
        path = Navigation.track(state.path, current, path, value)
        emit(value, pipeline, %{state | path: path})

      {:error, error} ->
        handle_error(error, pipeline, state)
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
    variables = Bindings.store(state.scope.variables, slot, value, origin)
    in_scope(body, current, pipeline, %{state.scope | variables: variables}, state)
  end

  defp emit(item, [{:destructure_input, binding, body, current} | pipeline], state) do
    match_pattern(item, binding, {:body, body, current}, pipeline, state)
  end

  defp emit({:array, values}, [{:pattern_values, slots, next} | pipeline], state) do
    vars = Enum.zip_reduce(slots, values, state.scope.variables, &Map.put(&3, &1, {&2, nil}))
    run_pattern_body(next, %{state.scope | variables: vars}, pipeline, state)
  end

  defp emit(item, [{:add_item, id} | pipeline], state) do
    {^id, {:add_finish, sum, outer, context}} = List.keyfind(state.pending, id, 0)

    case Add.push(sum, item) do
      {:ok, updated} ->
        frame = {id, {:add_finish, updated, outer, context}}
        advance(%{state | pending: List.keyreplace(state.pending, id, 0, frame)})

      {:error, error} ->
        handle_error(error, pipeline, state)
    end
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

  defp emit(value, [{:fold_update, id, mode} | pipeline], state) do
    case Fold.accept_update(state.pending, id, value, mode) do
      {:advance, pending} ->
        advance(%{state | pending: pending})

      {:extract, filter, current, pending} ->
        evaluate(filter, current, pipeline, %{state | pending: pending})
    end
  end

  defp emit(value, [{:assign_result, target, current} | pipeline], state) do
    run_assignment(target, current, {:assign, value}, pipeline, state)
  end

  defp emit(value, [{:compound_value, operator, target, current} | pipeline], state) do
    update = Assignment.compound_update(operator, value)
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

  defp emit(test, [{:regex_testmode, pattern, flags, current} | pipeline], state) do
    next = {:regex_flags, pattern, current, test == true}
    subexpression(flags, current, [next | pipeline], state)
  end

  defp emit(flags, [{:regex_flags, pattern, current, test?} | pipeline], state) do
    next = {:regex_pattern, flags, current, test?}
    subexpression(pattern, current, [next | pipeline], state)
  end

  defp emit(pattern, [{:regex_pattern, flags, current, test?} | pipeline], state) do
    cache = Map.get(state, :regex_cache)
    {result, next} = RegexEngine.run_cached(current, pattern, flags, test?, cache)
    state = if next === cache, do: state, else: Map.put(state, :regex_cache, next)
    emit_operation(result, pipeline, state)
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
    case Core.quantifier_result(value, decisive) do
      {:emit, result} -> emit(result, pipeline, state)
      :advance -> advance(state)
    end
  end

  defp emit(depth, [{:flatten_depth, current} | pipeline], state) do
    case Core.flatten_depth_action(depth) do
      {:error, message} -> handle_error(RuntimeError.from_value(message), pipeline, state)
      :run -> flatten(current, depth, pipeline, state)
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
    case Core.range_mode(Comparison.compare(step, 0), step) do
      :advance -> advance(state)
      mode -> run_range(start, stop, mode, pipeline, state)
    end
  end

  defp emit(value, [{:range_continue, stop, mode} | pipeline], state) do
    run_range(value, stop, mode, pipeline, state)
  end

  defp emit(count, [{:limit_count, generator, current} | pipeline], state) do
    case Core.limit_action(Comparison.compare(count, 0)) do
      :start_generator ->
        id = make_ref()
        pending = [{id, {:limit_remaining, count}} | state.pending]
        evaluate(generator, current, [{:limit_item, id} | pipeline], %{state | pending: pending})

      :advance ->
        advance(state)

      {:error, message} ->
        handle_error(RuntimeError.from_value(message), pipeline, state)
    end
  end

  defp emit(value, [{:limit_item, id} | pipeline], state) do
    {^id, {:limit_remaining, count}} = List.keyfind(state.pending, id, 0)

    case Limit.consume(state.pending, id, count) do
      {:ok, pending} ->
        emit(value, pipeline, %{state | pending: pending})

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

        finish_search(
          Search.nth(&advance/1, scan, index),
          :empty,
          pipeline,
          state
        )
    end
  end

  defp emit(value, [{:handler_boundary, _} | pipeline], state), do: emit(value, pipeline, state)

  defp emit(value, [{:alternative_result, id} | pipeline], state) do
    case Core.alternative_output(value, id, state.pending) do
      :advance -> advance(state)
      {:emit, value, pending} -> emit(value, pipeline, %{state | pending: pending})
    end
  end

  defp emit(value, [:raise_result | pipeline], state) do
    handle_error(RuntimeError.from_value(value), pipeline, state)
  end

  defp emit(value, [{:condition_result, _, _, _} = branch | pipeline], state),
    do: evaluate_core(branch, value, pipeline, state)

  defp emit(value, [:negate_result | pipeline], state) do
    emit_operation(Operators.negate(value), pipeline, state)
  end

  defp emit(right, [{:right_operand, operator, left, current} | pipeline], state) do
    {filter, original, continuation} =
      Core.binary_left_step(operator, left, right, current, pipeline)

    subexpression(filter, original, continuation, state)
  end

  defp emit(left, [{:left_operand, operator, right} | pipeline], state) do
    emit_operation(Operators.binary(operator, left, right), pipeline, state)
  end

  defp emit(key, [{:object_key, value, object, members, current} | pipeline], state) do
    object_value(key, value, object, members, current, pipeline, state)
  end

  defp emit(value, [{:object_value, key, object, members, current} | pipeline], state) do
    case Core.object_member_action(key) do
      :write -> build_object(members, Object.put(object, key, value), current, pipeline, state)
      :invalid_key -> handle_error(RuntimeError.invalid_object_key(key), pipeline, state)
    end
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
    case Navigation.flatten_action(state, current) do
      {:run, state} ->
        emit_operation(Flatten.run(current, depth), pipeline, state)

      {:invalid_path, state} ->
        handle_error(RuntimeError.invalid_path(current, :iterate), pipeline, state)
    end
  end

  defp run_range(current, stop, mode, pipeline, state) do
    finished = Core.range_finished?(current, stop, mode)

    case Core.range_action(finished, current, stop, mode, pipeline, state.pending, context(state)) do
      :advance -> advance(state)
      {:emit, value, pending} -> emit(value, pipeline, %{state | pending: pending})
    end
  end

  # Replacing the start value does not replace the original input passed to the end filter.
  defp range_stop_path({keys, :replaced, mode}, {keys, expected, mode} = path)
       when expected != :replaced,
       do: {path, true}

  defp range_stop_path(path, _input_path), do: {path, false}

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

  defp finish_search({:halt, scan}, on_empty, pipeline, state) do
    evaluate(on_empty, nil, pipeline, resume_collector(state, scan))
  end

  defp finish_search({[{:value, result}], scan}, _on_empty, pipeline, state) do
    emit(result, pipeline, %{resume_collector(state, scan) | path: scan.path})
  end

  defp finish_search({[{:error, error}], scan}, _on_empty, pipeline, state) do
    handle_error(error, pipeline, resume_collector(state, scan))
  end

  defp finish_search({[source_failure], scan}, _on_empty, _pipeline, state),
    do: {[source_failure], %{state | source: scan.source, pending: []}}

  # Reuse work from nested collectors without enlarging ordinary evaluator states.
  @compile {:inline, resume_collector: 2}
  defp resume_collector(state, %{array_index: _} = collected),
    do: Map.merge(state, Map.take(collected, [:source, :array_index, :regex_cache]))

  defp resume_collector(state, %{source: source, regex_cache: cache}),
    do: Map.merge(state, %{source: source, regex_cache: cache})

  defp resume_collector(state, collected), do: %{state | source: collected.source}

  defp isolate(filter, current, pipeline, state),
    do: isolate(filter, current, pipeline, state, {state.scope, nil})

  defp isolate(filter, current, pipeline, state, context) do
    %{state | pending: [{filter, current, pipeline, context}], each_input?: false}
  end

  # Predicates and computed keys can navigate without adding steps to the enclosing path.
  defp subexpression(filter, current, pipeline, %{path: nil} = state),
    do: evaluate(filter, current, pipeline, state)

  defp subexpression(filter, current, pipeline, state) do
    continuation = Navigation.subexpression(state.path, pipeline)
    evaluate(filter, current, continuation, %{state | path: nil})
  end

  defp match_pattern(item, {matchers, slots}, next, pipeline, state) do
    evaluate(Bindings.pattern_attempt(item, matchers, slots, next), item, pipeline, state)
  end

  defp run_pattern_body({:body, body, current}, scope, pipeline, state),
    do: in_scope(body, current, pipeline, scope, state)

  defp run_pattern_body({:fold, id, update, mode}, scope, pipeline, state) do
    {accumulator, pending} = Fold.take_accumulator(state.pending, id)
    continuation = [{:fold_update, id, mode} | restore_scope(pipeline, state.scope)]
    evaluate(update, accumulator, continuation, %{state | pending: pending, scope: scope})
  end

  defp emit_changed(value, pipeline, %{path: {keys, expected, mode}} = state)
       when value === expected and value not in [nil, true, false] do
    emit(value, pipeline, %{state | path: {keys, :replaced, mode}})
  end

  defp emit_changed(value, pipeline, state), do: emit(value, pipeline, state)

  defp finish_binding(:ordinary, _value, state), do: {nil, state}

  defp finish_binding({:capture, path}, value, state),
    do: {path_origin(state.path, value), %{state | path: path}}

  defp path_origin({keys, expected, {_, id}}, value) when expected === value and is_reference(id),
    do: {id, keys}

  defp path_origin(_path, _value), do: nil

  defp emit_binding_value(value, origin, pipeline, state) do
    if Navigation.binding_changes_path?(state.path, value, origin) do
      emit_changed(value, pipeline, state)
    else
      emit(value, pipeline, state)
    end
  end

  defp indices_key(current, pattern) do
    if Value.type(current) == "array" and Value.type(pattern) != "array",
      do: {:array, [pattern]},
      else: pattern
  end

  defp access_path(current, key, _optional?, pipeline, state)
       when is_array(current) and is_numeric(key) and is_nil(state.path) do
    {value, state} = ArrayIndex.read(current, key, state)
    emit(value, pipeline, state)
  end

  defp access_path(current, key, optional?, pipeline, state) do
    state = Navigation.prepare_navigation(state, current)

    result =
      if Navigation.path_intact?(state.path, current),
        do: Path.access(current, key),
        else: :invalid_path

    case Core.access_action(result, optional?) do
      {:ok, value} ->
        emit(value, pipeline, append_path(state, key, value))

      :advance ->
        advance(state)

      {:error, error} ->
        handle_error(error, pipeline, state)

      :invalid_path ->
        handle_error(RuntimeError.invalid_path(current, {:index, key}), pipeline, state)
    end
  end

  defp iterate_path(current, optional?, pipeline, state) do
    state = Navigation.prepare_navigation(state, current)

    if Navigation.path_intact?(state.path, current) do
      iterate(current, optional?, pipeline, state)
    else
      handle_error(RuntimeError.invalid_path(current, :iterate), pipeline, state)
    end
  end

  defp iterate(array, _optional?, pipeline, state) when is_list(array),
    do: array_item(array, 0, pipeline, state.pending, context(state), state)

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

  # Restore the iteration context and replace its pending frame in one update.
  defp array_item(items, index, pipeline, pending, context, state) do
    case Core.array_item(items, index, pipeline, pending, context) do
      :advance ->
        advance(state)

      {:emit, value, next} ->
        state = resume(state, next, context)
        emit(value, pipeline, append_path(state, index, value))
    end
  end

  defp append_path(%{path: nil} = state, _key, _value), do: state

  defp append_path(state, key, value),
    do: %{state | path: Navigation.append(state.path, key, value)}

  defp collect_array(filter, current, pipeline, state) do
    collection = isolate(filter, current, [], state, context(state))
    {result, collected} = ArrayCollector.collect(&advance/1, collection)
    state = resume_collector(state, collected)

    case result do
      {:value, array} -> emit_changed(array, pipeline, state)
      {:error, error} -> handle_error(error, pipeline, state)
      source_failure -> {[source_failure], %{state | pending: []}}
    end
  end

  defp run_assignment(target, current, operation, pipeline, state) do
    case apply_assignment(target, current, operation, state) do
      {{:ok, root, deletions}, source} ->
        finish_assignment(root, deletions, operation, pipeline, %{state | source: source})

      {{:error, error}, source} ->
        handle_error(error, pipeline, %{state | source: source})

      {source_failure, source} ->
        {[source_failure], %{state | source: source, pending: []}}
    end
  end

  # A static field has exactly one path. Path.get/set still validate the
  # container before the update can run, including missing and null fields.
  defp apply_assignment({:access, key}, current, operation, %{path: nil} = state)
       when is_binary(key),
       do: assign_path(current, [key], operation, [], state)

  defp apply_assignment(target, current, operation, state) do
    # Path tracking can observe the intermediate root and deferred deletions.
    plan =
      if is_nil(state.path) and (target == :iterate or match?({:pipe, _, _}, target)),
        do: ArrayUpdate.plan(target, current),
        else: :fallback

    case plan do
      :fallback ->
        paths = isolate({:path, target}, current, [], state)
        Assignment.apply_paths(paths, current, operation, [], &advance/1, &assign_path/5)

      {:array, _, _, suffix} = plan ->
        ArrayUpdate.run(plan, current, state.source, array_edit(operation, suffix, state))
    end
  end

  defp array_edit(operation, suffix, state) do
    case Projection.edit(operation, suffix) do
      :fallback ->
        fn item, path, source ->
          assign_path(item, path, operation, [], %{state | source: source})
        end

      project ->
        project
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

  defp finish_assignment(root, [], _operation, pipeline, state), do: emit(root, pipeline, state)

  defp finish_assignment(root, deletions, _operation, pipeline, state) do
    # Keep array positions stable until every update has run.
    case Path.delete(root, deletions) do
      {:ok, value, _changed?} -> emit(value, pipeline, state)
      {:error, error} -> handle_error(error, pipeline, state)
    end
  end

  defp assign_path(root, path, {:assign, value}, deletions, state) do
    Assignment.write_literal(root, path, value, deletions, state.source)
  end

  defp assign_path(root, path, {:update, update, context}, deletions, state) do
    Assignment.update_path(
      root,
      path,
      deletions,
      state.source,
      &isolate(update, &1, [], state, context),
      &advance/1
    )
  end

  defp in_scope(filter, current, pipeline, scope, state) do
    evaluate(filter, current, restore_scope(pipeline, state.scope), %{state | scope: scope})
  end

  defp call({:argument, filter, scope}, _id, [], current, pipeline, state) do
    in_scope(filter, current, pipeline, scope, state)
  end

  defp call({:definition, params, body, scope} = closure, id, arguments, current, pipeline, state) do
    scope = Bindings.definition_scope(scope, id, closure, params, arguments, state.scope)
    in_scope(body, current, pipeline, scope, state)
  end

  defp build_object([], object, _current, pipeline, state),
    do: emit_changed(object, pipeline, state)

  defp build_object([{{:literal, key}, value} | members], object, current, pipeline, state),
    do: object_value(key, value, object, members, current, pipeline, state)

  defp build_object([{key, value} | members], object, current, pipeline, state) do
    field = Core.object_key_frame(value, object, members, current)
    subexpression(key, current, [field | pipeline], state)
  end

  defp object_value(key, value, object, members, current, pipeline, state) do
    {filter, original, continuation} =
      Core.object_value_step(key, value, object, members, current, pipeline)

    subexpression(filter, original, continuation, state)
  end

  defp emit_item(value, key, filter, cursor, pipeline, state) do
    state = defer(filter, cursor, pipeline, state)
    emit(value, pipeline, append_path(state, key, value))
  end

  defp fold_input(:reduce, id, state) do
    {current, pending} = Fold.take_input(state.pending, id)
    {current, %{state | pending: pending}}
  end

  defp fold_input({:foreach, _}, current, state), do: {current, state}

  defp handle_error(error, pipeline, state) do
    case ErrorHandler.route(error, pipeline, state.pending) do
      :uncaught ->
        {[{:error, error}], %{state | pending: []}}

      {:caught, handler, value, continuation, context, pending} ->
        evaluate(handler, value, continuation, resume(state, pending, context))
    end
  end

  defp read_input(state, request) do
    case Input.next(state.source) do
      {:ok, value, source} ->
        :atomics.add(state.counters, 2, 1)
        consume_input(request, value, source, state)

      :done ->
        end_input(request, %{state | source: :done})

      {:source_failure, kind, reason, stack} ->
        {[{:source_failure, kind, reason, stack}], %{state | source: :done, pending: []}}
    end
  end

  defp consume_input(:top_level, value, source, state) do
    state = if is_map_key(state, :array_index), do: Map.delete(state, :array_index), else: state
    evaluate(state.filter, value, [], %{state | source: source, scope: @empty_scope, path: nil})
  end

  defp consume_input({:input, pipeline, _eof}, value, source, state),
    do: emit_changed(value, pipeline, %{state | source: source})

  defp consume_input(
         {:inputs, [{:inputs, _, pipeline, {scope, path}} | _] = pending},
         value,
         source,
         state
       ) do
    state = %{state | source: source, pending: pending, scope: scope, path: path}
    emit_changed(value, pipeline, state)
  end

  defp end_input(:top_level, state), do: {:halt, state}

  defp end_input({:inputs, [{:inputs, _, _, context} | pending]}, state),
    do: advance(resume(state, pending, context))

  defp end_input({:input, pipeline, eof}, state),
    do: handle_error(RuntimeError.from_value(eof), pipeline, state)

  defp halt_status(code) when is_float(code) and code >= -2_147_483_648 and code < 2_147_483_648,
    do: trunc(code)

  defp halt_status(_code), do: -2_147_483_648

  defp output({:halt_error, error}, on_error), do: output({:error, error}, on_error)
  defp output({:value, value}, _on_error), do: to_value(value)
  defp output({:error, error}, :emit), do: {:error, external_error(error)}
  defp output({:error, error}, :raise), do: raise(external_error(error))

  defp output({:source_failure, kind, reason, stack}, _on_error),
    do: :erlang.raise(kind, reason, stack)

  defp external_error(%RuntimeError{payload: {:value, value}} = error) do
    %{error | payload: {:value, to_value(value)}}
  end

  defp external_error(error), do: error

  defp to_value(%Object{fields: fields, reverse_keys: keys})
       when map_size(fields) <= 4 and length(keys) == map_size(fields),
       do: convert_fields(keys, fields)

  defp to_value(%Object{fields: fields}) do
    Map.new(fields, fn {key, value} -> {key, to_value(value)} end)
  end

  defp to_value({:array, items}), do: Enum.map(items, &to_value/1)
  defp to_value({:number, value}), do: Number.to_value(value)
  defp to_value({:decimal, _, _, _, _} = value), do: value |> Decimal.value() |> Number.to_value()
  defp to_value(value), do: value

  # Small records already carry their field names. Only replace values that
  # need conversion, without materializing key/value pairs and a second map.
  defp convert_fields([], fields), do: fields

  defp convert_fields([key | rest], fields) do
    value = Map.fetch!(fields, key)
    converted = to_value(value)
    next = if converted === value, do: fields, else: %{fields | key => converted}
    convert_fields(rest, next)
  end
end
