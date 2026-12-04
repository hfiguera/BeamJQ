defmodule BeamJQ.Evaluator.ArrayCollector do
  @moduledoc false

  def collect(advance, state), do: collect(advance, state, [])

  defp collect(advance, state, reversed) do
    case advance.(state) do
      {:halt, final} -> {{:value, {:array, :lists.reverse(reversed, [])}}, final}
      {[{:value, value}], next} -> collect(advance, next, [value | reversed])
      {[error], final} -> {error, final}
    end
  end
end
