defmodule BeamJQ.Evaluator.Fold do
  @moduledoc false

  def take_input(pending, id) do
    # jq moves the original input into the first generator run of a reduce.
    {^id, {:reduce_input, current}} = List.keyfind(pending, id, 0)
    {current, List.keyreplace(pending, id, 0, {id, {:reduce_input, nil}})}
  end

  # jq moves the accumulator into UPDATE. An empty update leaves it null.
  def take_accumulator(pending, id), do: replace_accumulator(pending, id, nil)

  def accept_update(pending, id, value, mode) do
    {_previous, pending} = replace_accumulator(pending, id, value)

    case mode do
      :reduce -> {:advance, pending}
      {:foreach, extract} -> {:extract, extract, value, pending}
    end
  end

  defp replace_accumulator(pending, id, value) do
    {^id, {:fold_finish, previous, mode, pipeline, context}} = List.keyfind(pending, id, 0)
    frame = {id, {:fold_finish, value, mode, pipeline, context}}
    {previous, List.keyreplace(pending, id, 0, frame)}
  end
end
