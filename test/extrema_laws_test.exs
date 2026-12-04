defmodule BeamJQ.ExtremaLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Extrema

  laws "extrema selection" do
    postlude("extrema_laws")
    termination_suffix(&Extrema.scan/5, ~LEAN"partial_fixpoint")

    law(tied_minimum_keeps_first(first, second, key),
      expects: Extrema.select(:min, [first, second], [key, key], &tie/2) === {:ok, first},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => tied_minimum_law depth first second key⟩
      """
    )

    law(tied_maximum_keeps_last(first, second, key),
      expects: Extrema.select(:max, [first, second], [key, key], &tie/2) === {:ok, second},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => tied_maximum_law depth first second key⟩
      """
    )
  end

  defp tie(_left, _right), do: :eq
end
