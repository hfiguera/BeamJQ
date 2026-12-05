defmodule BeamJQ.Evaluator.ErrorHandler do
  @moduledoc false

  alias BeamJQ.RuntimeError

  def install(id, handler, pipeline, pending, context) do
    boundary = {:handler_boundary, id}
    {[boundary | pipeline], [{boundary, handler, context} | pending]}
  end

  def route(error, pipeline, pending) do
    case unwind(pipeline, pending) do
      :uncaught ->
        :uncaught

      {:caught, handler, continuation, context, remaining} ->
        {:caught, handler, RuntimeError.catch_value(error), continuation, context, remaining}
    end
  end

  def unwind(pipeline, pending) do
    case active_boundary(pipeline) do
      [] ->
        :uncaught

      [boundary | continuation] ->
        [{^boundary, handler, context} | remaining] = pending_boundary(pending, boundary)
        {:caught, handler, continuation, context, remaining}
    end
  end

  # Suspended handlers protect only filters whose continuation reaches their
  # boundary. Looking only at the pending queue can catch an unrelated error.
  defp active_boundary([]), do: []

  defp active_boundary([entry | rest] = pipeline) do
    if active?(entry), do: pipeline, else: active_boundary(rest)
  end

  defp active?({:handler_boundary, _id}), do: true
  defp active?(_entry), do: false

  defp pending_boundary([], _boundary), do: []

  defp pending_boundary([entry | rest] = pending, boundary) do
    if matches?(entry, boundary), do: pending, else: pending_boundary(rest, boundary)
  end

  defp matches?({candidate, _handler, _context}, boundary), do: candidate === boundary
  defp matches?(_entry, _boundary), do: false
end
