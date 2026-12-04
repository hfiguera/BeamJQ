defmodule BeamJQ.Evaluator do
  @moduledoc false

  alias BeamJQ.{Program, RuntimeError}

  def stream(%Program{filter: filter}, values, null_input, on_error) do
    Stream.resource(
      fn ->
        pending = if null_input, do: [{filter, nil, []}], else: []

        %{
          source: {:unopened, values},
          pending: pending,
          filter: filter,
          each_input?: not null_input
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
      fn value, state -> evaluate(filter, value, [], state) end,
      &{:halt, &1}
    )
  end

  defp advance(%{pending: [{filter, current, pipeline} | pending]} = state) do
    evaluate(filter, current, pipeline, %{state | pending: pending})
  end

  defp evaluate(:identity, current, pipeline, state), do: emit(current, pipeline, state)
  defp evaluate(:empty, _current, _pipeline, state), do: advance(state)
  defp evaluate({:literal, value}, _current, pipeline, state), do: emit(value, pipeline, state)

  defp evaluate(:inputs, current, pipeline, state) do
    read_input(
      state,
      fn value, state ->
        pending = [{:inputs, current, pipeline} | state.pending]
        emit(value, pipeline, %{state | pending: pending})
      end,
      &advance/1
    )
  end

  defp evaluate({:access, key}, current, pipeline, state) do
    case lookup(current, key) do
      {:ok, value} -> emit(value, pipeline, state)
      {:error, error} -> {[{:error, error}], %{state | pending: []}}
    end
  end

  defp evaluate({:comma, []}, _current, _pipeline, state), do: advance(state)

  defp evaluate({:comma, [first | rest]}, current, pipeline, state) do
    pending = [{{:comma, rest}, current, pipeline} | state.pending]
    evaluate(first, current, pipeline, %{state | pending: pending})
  end

  defp evaluate({:pipe, left, right}, current, pipeline, state) do
    evaluate(left, current, [right | pipeline], state)
  end

  defp emit(value, [], state), do: {[{:value, value}], state}

  defp emit(value, [filter | pipeline], state) do
    evaluate(filter, value, pipeline, state)
  end

  defp lookup(nil, _key), do: {:ok, nil}
  defp lookup(map, key) when is_map(map) and is_binary(key), do: {:ok, Map.get(map, key)}

  defp lookup(list, index) when is_list(list) and is_integer(index),
    do: {:ok, Enum.at(list, index)}

  defp lookup(value, key), do: {:error, RuntimeError.invalid_index(value, key)}

  defp read_input(%{source: :done} = state, _on_value, on_end), do: on_end.(state)

  defp read_input(state, on_value, on_end) do
    case pull(state.source) do
      {:suspended, value, next} ->
        on_value.(value, %{state | source: {:suspended, next}})

      {tag, _acc} when tag in [:done, :halted] ->
        on_end.(%{state | source: :done})

      {:source_failure, kind, reason, stack} ->
        {[{:source_failure, kind, reason, stack}], %{state | source: :done, pending: []}}
    end
  end

  # The suspended reduction is shared by top-level inputs and inputs inside a filter.
  # If pulling raises, the source has already unwound its own resources.
  defp pull(source) do
    case source do
      {:unopened, values} ->
        Enumerable.reduce(values, {:cont, nil}, fn value, _acc -> {:suspend, value} end)

      {:suspended, next} ->
        next.({:cont, nil})
    end
  catch
    kind, reason -> {:source_failure, kind, reason, __STACKTRACE__}
  end

  defp close(%{source: {:suspended, next}}), do: next.({:halt, nil})
  defp close(_state), do: :ok

  defp output({:value, value}, _on_error), do: value
  defp output({:error, error}, :emit), do: {:error, error}
  defp output({:error, error}, :raise), do: raise(error)

  defp output({:source_failure, kind, reason, stack}, _on_error),
    do: :erlang.raise(kind, reason, stack)
end
