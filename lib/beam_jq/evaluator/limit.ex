defmodule BeamJQ.Evaluator.Limit do
  @moduledoc false

  def update_pending(pending, id, remaining, :gt) do
    List.keyreplace(pending, id, 0, {id, {:limit_remaining, remaining}})
  end

  def update_pending(pending, id, _remaining, _exhausted) do
    # Drop the generator's alternatives and its boundary. Keep the caller's work.
    [{^id, _frame} | rest] = boundary(pending, id)
    rest
  end

  defp boundary([], _id), do: []
  defp boundary([{id, _frame} | _] = pending, id), do: pending
  defp boundary([_frame | rest], id), do: boundary(rest, id)
end
