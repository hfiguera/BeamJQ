defmodule BeamJQ.Evaluator.Search do
  @moduledoc false

  def first(advance, scan), do: advance.(scan)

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
