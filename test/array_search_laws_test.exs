defmodule BeamJQ.ArraySearchLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.ArraySearch

  laws "binary search of sorted arrays" do
    postlude("array_search_laws")
    termination_suffix(&ArraySearch.seek/5, ~LEAN"partial_fixpoint")

    law(search_finds_the_only_value(value),
      expects: ArraySearch.search({value}, value, &equal/2) === {:ok, {:number, 0}},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => finds_single_value_law depth value⟩
      """
    )
  end

  defp equal(_left, _right), do: :eq
end
