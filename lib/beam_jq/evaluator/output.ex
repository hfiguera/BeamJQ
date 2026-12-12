defmodule BeamJQ.Evaluator.Output do
  @moduledoc false

  alias BeamJQ.{Decimal, Number, Object, RuntimeError}
  alias BeamJQ.Evaluator.Input

  # Only public streams may unwrap jq values. Internal events must retain
  # ordered objects and exact decimals for subsequent filters.
  def project(values, project, on_error) when is_list(values) or is_struct(values, Range) do
    fn acc, reduce ->
      Input.reduce(values, acc, &project_one(project.(&1), &2, reduce, on_error))
    end
  end

  def project(values, project, on_error), do: stream(Input.project(values, project), on_error)

  @compile {:inline, project_one: 4}
  defp project_one({:ok, value}, acc, reduce, _on_error), do: reduce.(to_value(value), acc)
  defp project_one(:skip, acc, _reduce, _on_error), do: {:cont, acc}

  defp project_one({:error, _} = error, acc, reduce, on_error),
    do: reduce.(output(error, on_error), acc)

  def stream(events, on_error) do
    # Each event produces at most one public result. Convert it in the
    # consumer so a raised error closes the cursor *after* the latest read.
    fn acc, reduce ->
      Enumerable.reduce(events, acc, fn
        :halt, acc -> {:cont, acc}
        event, acc -> reduce.(output(event, on_error), acc)
      end)
    end
  end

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

  def to_value(%Object{fields: fields, reverse_keys: keys})
      when map_size(fields) <= 4 and length(keys) == map_size(fields),
      do: convert_fields(keys, fields)

  def to_value(%Object{fields: fields}) do
    Map.new(fields, fn {key, value} -> {key, to_value(value)} end)
  end

  def to_value({:array, items}), do: Enum.map(items, &to_value/1)
  def to_value({:number, value}), do: Number.to_value(value)
  def to_value({:decimal, _, _, _, _} = value), do: value |> Decimal.value() |> Number.to_value()
  def to_value(value), do: value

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
