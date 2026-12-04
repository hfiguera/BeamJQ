defmodule BeamJQ.Evaluator do
  @moduledoc false

  alias BeamJQ.Program

  def stream(%Program{filters: filters, after_inputs: nil}, values, null_input) do
    values = if null_input, do: [nil], else: values
    Stream.flat_map(values, &evaluate(filters, &1))
  end

  def stream(%Program{filters: filters, after_inputs: after_inputs}, values, null_input) do
    values = if null_input, do: Stream.concat([nil], values), else: values

    Stream.transform(
      values,
      fn -> :initial end,
      fn
        current, :initial -> {evaluate(filters, current), {:current, current}}
        value, state -> {[value], state}
      end,
      fn
        :initial -> {[], :initial}
        {:current, current} = state -> {evaluate(after_inputs, current), state}
      end,
      fn _state -> :ok end
    )
  end

  defp evaluate(filters, current) do
    Enum.flat_map(filters, fn
      :identity -> [current]
      :empty -> []
      {:literal, value} -> [value]
    end)
  end
end
