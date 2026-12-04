defmodule BeamJQ.Evaluator do
  @moduledoc false

  import BeamJQ.Number, only: [is_numeric: 1]
  alias BeamJQ.{Decimal, Number, Object, Operators, Program, RuntimeError}

  @empty_scope %{variables: %{}, functions: %{}}
  @min_index -2_147_483_648
  @max_index 2_147_483_647

  def stream(%Program{filter: filter}, values, null_input, on_error) do
    Stream.resource(
      fn ->
        pending = if null_input, do: [{filter, nil, [], @empty_scope}], else: []

        %{
          source: {:unopened, values},
          pending: pending,
          filter: filter,
          each_input?: not null_input,
          scope: @empty_scope
        }
      end,
      &advance/1,
      &close/1
    )
    |> Stream.map(&output(&1, on_error))
  end

  defp advance(%{pending: [], each_input?: false} = state), do: {:halt, state}

  defp advance(%{pending: [], filter: filter} = state) do
    read_input(
      state,
      fn value, state -> evaluate(filter, value, [], %{state | scope: @empty_scope}) end,
      &{:halt, &1}
    )
  end

  defp advance(%{pending: [{{:handler_boundary, _}, _handler, _scope} | pending]} = state) do
    advance(%{state | pending: pending})
  end

  defp advance(%{pending: [{_id, {:reduce_input, _current}} | pending]} = state) do
    advance(%{state | pending: pending})
  end

  defp advance(
         %{pending: [{_id, {:fold_finish, value, :reduce, pipeline, scope}} | pending]} = state
       ) do
    emit(value, pipeline, %{state | pending: pending, scope: scope})
  end

  defp advance(
         %{pending: [{_id, {:fold_finish, _value, {:foreach, _}, _pipeline, _scope}} | pending]} =
           state
       ) do
    advance(%{state | pending: pending})
  end

  defp advance(
         %{pending: [{_id, :alternative_fallback, fallback, current, pipeline, scope} | pending]} =
           state
       ) do
    evaluate(fallback, current, pipeline, %{state | pending: pending, scope: scope})
  end

  defp advance(%{pending: [{filter, current, pipeline, scope} | pending]} = state) do
    evaluate(filter, current, pipeline, %{state | pending: pending, scope: scope})
  end

  defp evaluate(:identity, current, pipeline, state), do: emit(current, pipeline, state)
  defp evaluate(:empty, _current, _pipeline, state), do: advance(state)
  defp evaluate({:literal, value}, _current, pipeline, state), do: emit(value, pipeline, state)
  defp evaluate(:not, current, pipeline, state), do: emit(not truthy?(current), pipeline, state)
  defp evaluate(:truthy, current, pipeline, state), do: emit(truthy?(current), pipeline, state)

  defp evaluate({:variable, slot}, _current, pipeline, state) do
    emit(Map.fetch!(state.scope.variables, slot), pipeline, state)
  end

  defp evaluate({:bind, slot, source, body}, current, pipeline, state) do
    binding = {:binding_result, slot, body, current}
    evaluate(source, current, [binding | pipeline], state)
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
    evaluate(condition, current, [branch | pipeline], state)
  end

  defp evaluate({:alternative, left, right}, current, pipeline, state) do
    id = make_ref()
    fallback = {id, :alternative_fallback, right, current, pipeline, state.scope}

    evaluate(left, current, [{:alternative_result, id} | pipeline], %{
      state
      | pending: [fallback | state.pending]
    })
  end

  defp evaluate({:try, body, handler}, current, pipeline, state) do
    boundary = {:handler_boundary, make_ref()}
    pending = [{boundary, handler, state.scope} | state.pending]
    evaluate(body, current, [boundary | pipeline], %{state | pending: pending})
  end

  defp evaluate({:raise, filter}, current, pipeline, state) do
    evaluate(filter, current, [:raise_result | pipeline], state)
  end

  defp evaluate({:array, filter}, current, pipeline, state) do
    collection = %{state | pending: [{filter, current, [], state.scope}], each_input?: false}
    {result, source} = collect_array(collection, [])
    state = %{state | source: source}

    case result do
      {:value, array} -> emit(array, pipeline, state)
      {:error, error} -> handle_error(error, pipeline, state)
      source_failure -> {[source_failure], %{state | pending: []}}
    end
  end

  defp evaluate({:object, members}, current, pipeline, state) do
    build_object(members, %Object{}, current, pipeline, state)
  end

  defp evaluate({:negate, filter}, current, pipeline, state) do
    evaluate(filter, current, [:negate_result | pipeline], state)
  end

  defp evaluate({:binary, operator, left, right}, current, pipeline, state) do
    # jq evaluates the right filter first and runs the left filter for each result.
    evaluate(right, current, [{:right_operand, operator, left, current} | pipeline], state)
  end

  defp evaluate(:inputs, current, pipeline, state) do
    read_input(
      state,
      fn value, state ->
        pending = [{:inputs, current, pipeline, state.scope} | state.pending]
        emit(value, pipeline, %{state | pending: pending})
      end,
      &advance/1
    )
  end

  defp evaluate({:access, key}, current, pipeline, state) do
    case lookup(current, key) do
      {:ok, value} -> emit(value, pipeline, state)
      {:error, error} -> handle_error(error, pipeline, state)
    end
  end

  defp evaluate({:index_variable, variable}, current, pipeline, state) do
    evaluate(variable, current, [{:index_result, current} | pipeline], state)
  end

  defp evaluate({:slice, first, last}, current, pipeline, state) do
    case slice(current, first, last) do
      {:ok, value} -> emit(value, pipeline, state)
      {:error, error} -> handle_error(error, pipeline, state)
    end
  end

  defp evaluate(:iterate, array, pipeline, state) when is_list(array),
    do: evaluate(:array_items, array, pipeline, state)

  defp evaluate(:iterate, {:array, items}, pipeline, state),
    do: evaluate(:array_items, items, pipeline, state)

  defp evaluate(:iterate, %Object{fields: fields} = object, pipeline, state),
    do: evaluate(:constructed_items, {Object.keys(object), fields}, pipeline, state)

  defp evaluate(:iterate, object, pipeline, state) when is_map(object),
    do: evaluate(:object_items, :maps.iterator(object), pipeline, state)

  defp evaluate(:iterate, value, pipeline, state),
    do: handle_error(RuntimeError.invalid_iteration(value), pipeline, state)

  defp evaluate(:array_items, [], _pipeline, state), do: advance(state)

  defp evaluate(:array_items, [value | rest], pipeline, state) do
    emit_item(value, :array_items, rest, pipeline, state)
  end

  defp evaluate(:object_items, iterator, pipeline, state) do
    case :maps.next(iterator) do
      {_key, value, rest} -> emit_item(value, :object_items, rest, pipeline, state)
      :none -> advance(state)
    end
  end

  defp evaluate(:constructed_items, {[], _fields}, _pipeline, state), do: advance(state)

  defp evaluate(:constructed_items, {[key | rest], fields}, pipeline, state) do
    emit_item(Map.fetch!(fields, key), :constructed_items, {rest, fields}, pipeline, state)
  end

  defp evaluate({:optional, filter}, current, pipeline, state) do
    evaluate({:try, filter, :empty}, current, pipeline, state)
  end

  defp evaluate({:comma, []}, _current, _pipeline, state), do: advance(state)

  defp evaluate({:comma, [first | rest]}, current, pipeline, state) do
    pending = [{{:comma, rest}, current, pipeline, state.scope} | state.pending]
    evaluate(first, current, pipeline, %{state | pending: pending})
  end

  defp evaluate({:pipe, left, right}, current, pipeline, state) do
    evaluate(left, current, [right | pipeline], state)
  end

  defp emit(value, [], state), do: {[{:value, value}], state}

  defp emit(value, [{:restore_scope, scope} | pipeline], state) do
    emit(value, pipeline, %{state | scope: scope})
  end

  defp emit(value, [{:binding_result, slot, body, current} | pipeline], state) do
    scope = %{state.scope | variables: Map.put(state.scope.variables, slot, value)}
    in_scope(body, current, pipeline, scope, state)
  end

  defp emit(initial, [{:fold_initial, source, slot, update, mode, input} | pipeline], state) do
    {current, state} = fold_input(mode, input, state)
    id = make_ref()
    pending = [{id, {:fold_finish, initial, mode, pipeline, state.scope}} | state.pending]

    evaluate(source, current, [{:fold_item, id, slot, update, mode} | pipeline], %{
      state
      | pending: pending
    })
  end

  defp emit(item, [{:fold_item, id, slot, update, mode} | pipeline], state) do
    # jq moves the accumulator into UPDATE. An empty update leaves it null.
    {accumulator, state} = replace_accumulator(state, id, nil)
    scope = %{state.scope | variables: Map.put(state.scope.variables, slot, item)}
    continuation = [{:fold_update, id, mode} | restore_scope(pipeline, state.scope)]
    evaluate(update, accumulator, continuation, %{state | scope: scope})
  end

  defp emit(value, [{:fold_update, id, :reduce} | _pipeline], state) do
    {_previous, state} = replace_accumulator(state, id, value)
    advance(state)
  end

  defp emit(value, [{:fold_update, id, {:foreach, extract}} | pipeline], state) do
    {_previous, state} = replace_accumulator(state, id, value)
    evaluate(extract, value, pipeline, state)
  end

  defp emit(key, [{:index_result, current} | pipeline], state) do
    emit_operation(lookup_variable(current, key), pipeline, state)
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
    evaluate(left, current, [{:left_operand, operator, right} | pipeline], state)
  end

  defp emit(left, [{:left_operand, operator, right} | pipeline], state) do
    emit_operation(Operators.binary(operator, left, right), pipeline, state)
  end

  defp emit(key, [{:object_key, value, object, members, current} | pipeline], state) do
    field = {:object_value, key, object, members, current}
    evaluate(value, current, [field | pipeline], state)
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

  defp emit_operation({:ok, value}, pipeline, state), do: emit(value, pipeline, state)
  defp emit_operation({:error, error}, pipeline, state), do: handle_error(error, pipeline, state)

  defp truthy?(value), do: value not in [false, nil]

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

  defp build_object([], object, _current, pipeline, state), do: emit(object, pipeline, state)

  defp build_object([{key, value} | members], object, current, pipeline, state) do
    field = {:object_key, value, object, members, current}
    evaluate(key, current, [field | pipeline], state)
  end

  defp emit_item(value, filter, cursor, pipeline, state) do
    pending = [{filter, cursor, pipeline, state.scope} | state.pending]
    emit(value, pipeline, %{state | pending: pending})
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
        [{^boundary, handler, scope} | pending] =
          Enum.drop_while(state.pending, &(not match?({^boundary, _, _}, &1)))

        evaluate(handler, RuntimeError.catch_value(error), pipeline, %{
          state
          | pending: pending,
            scope: scope
        })
    end
  end

  defp lookup(nil, _key), do: {:ok, nil}

  defp lookup(%Object{fields: fields}, key) when is_binary(key), do: {:ok, Map.get(fields, key)}

  defp lookup(map, key) when is_map(map) and is_binary(key), do: {:ok, Map.get(map, key)}

  defp lookup(list, index) when is_list(list) and is_integer(index),
    do: {:ok, Enum.at(list, index)}

  defp lookup({:array, items}, index) when is_integer(index), do: {:ok, Enum.at(items, index)}

  defp lookup(value, key), do: {:error, RuntimeError.invalid_index(value, key)}

  defp lookup_variable(value, key) when is_binary(key), do: lookup(value, key)
  defp lookup_variable(nil, key) when is_numeric(key), do: {:ok, nil}

  defp lookup_variable({:array, items}, key) when is_numeric(key), do: lookup_variable(items, key)

  defp lookup_variable(items, key) when is_list(items) and is_numeric(key) do
    case Number.double(key) do
      :nan -> {:ok, nil}
      :negative_infinity -> lookup(items, @min_index)
      :positive_infinity -> lookup(items, @max_index)
      number -> lookup(items, number |> trunc() |> max(@min_index) |> min(@max_index))
    end
  end

  defp lookup_variable(value, key), do: {:error, RuntimeError.invalid_index(value, key)}

  defp slice(nil, _first, _last), do: {:ok, nil}

  defp slice(array, first, last) when is_list(array), do: {:ok, slice_list(array, first, last)}

  defp slice({:array, items}, first, last), do: {:ok, {:array, slice_list(items, first, last)}}

  defp slice(string, first, last) when is_binary(string) do
    codepoints = string |> String.to_charlist() |> slice_list(first, last)
    {:ok, List.to_string(codepoints)}
  end

  defp slice(value, first, last), do: {:error, RuntimeError.invalid_slice(value, first, last)}

  defp slice_list(values, first, last) do
    size = length(values)
    start = slice_bound(first, size, 0)
    stop = slice_bound(last, size, size)
    Enum.slice(values, start, max(stop - start, 0))
  end

  defp slice_bound(nil, _size, default), do: default
  defp slice_bound(index, size, _default) when index < 0, do: max(index + size, 0)
  defp slice_bound(index, size, _default), do: min(index, size)

  defp read_input(%{source: :done} = state, _on_value, on_end), do: on_end.(state)

  defp read_input(state, on_value, on_end) do
    case pull(state.source) do
      {:suspended, {:value, value}, next} ->
        on_value.(value, %{state | source: {:suspended, next}})

      {tag, {:value, value}} when tag in [:done, :halted] ->
        on_value.(value, %{state | source: :done})

      {tag, :unread} when tag in [:done, :halted] ->
        on_end.(%{state | source: :done})

      {:source_failure, kind, reason, stack} ->
        {[{:source_failure, kind, reason, stack}], %{state | source: :done, pending: []}}
    end
  end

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

  defp close(%{source: {:suspended, next}}), do: next.({:halt, :unread})
  defp close(_state), do: :ok

  defp output({:value, value}, _on_error), do: to_value(value)
  defp output({:error, error}, :emit), do: {:error, external_error(error)}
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
  defp to_value({:decimal, _, _, _, _} = value), do: Decimal.to_float(value)
  defp to_value(value), do: value
end
