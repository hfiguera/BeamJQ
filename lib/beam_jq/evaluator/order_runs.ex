defmodule BeamJQ.Evaluator.OrderRuns do
  @moduledoc false

  def collect(mode, entries, equal), do: collect(mode, entries, equal, [])

  defp collect(_mode, [], _equal, output), do: :lists.reverse(output, [])

  defp collect(:unique, [{key, first} | entries], equal, output) do
    {nil, remaining} = run_tail(entries, key, equal, nil)
    collect(:unique, remaining, equal, [first | output])
  end

  defp collect(:group, [{key, first} | entries], equal, output) do
    {reversed, remaining} = run_tail(entries, key, equal, [first])
    group = {:array, :lists.reverse(reversed, [])}
    collect(:group, remaining, equal, [group | output])
  end

  defp run_tail([], _key, _equal, values), do: {values, []}

  defp run_tail([{next_key, value} | rest] = entries, key, equal, values) do
    if equal.(key, next_key) do
      values = if is_nil(values), do: nil, else: [value | values]
      run_tail(rest, key, equal, values)
    else
      {values, entries}
    end
  end
end
