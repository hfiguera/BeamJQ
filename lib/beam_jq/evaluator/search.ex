defmodule BeamJQ.Evaluator.Search do
  @moduledoc false

  alias BeamJQ.{Comparison, Operators}

  def first(advance, scan), do: advance.(scan)

  def nth(advance, scan, index), do: nth(advance, scan, index, &step_index/1)

  def nth(advance, scan, index, step_index) do
    nth_result(advance, advance.(scan), index, step_index)
  end

  defp nth_result(advance, {[{:value, _}], scan} = result, index, step_index) do
    case step_index.(index) do
      :select -> result
      {:continue, remaining} -> nth_result(advance, advance.(scan), remaining, step_index)
      {:error, error} -> {[{:error, error}], scan}
    end
  end

  defp nth_result(_advance, result, _index, _step_index), do: result

  def step_index(index) do
    case Operators.binary(:subtract, index, 1) do
      {:ok, remaining} ->
        if Comparison.compare(remaining, 0) == :lt,
          do: :select,
          else: {:continue, remaining}

      {:error, _error} = error ->
        error
    end
  end

  def last(advance, scan, caller_path) do
    last_result(advance, advance.(scan), {:halt, caller_path}, caller_path)
  end

  defp last_result(advance, {[{:value, _}] = output, %{path: found} = scan}, _previous, path) do
    last_result(advance, advance.(scan), {output, last_path(path, found)}, path)
  end

  defp last_result(_advance, {:halt, scan}, {output, path}, _caller_path),
    do: {output, %{scan | path: path}}

  defp last_result(_advance, result, _previous, _caller_path), do: result

  # Exhausting the generator restores the caller's path.
  defp last_path({keys, _, mode}, {keys, :replaced, mode} = path), do: path
  defp last_path(path, _scan_path), do: path
end
