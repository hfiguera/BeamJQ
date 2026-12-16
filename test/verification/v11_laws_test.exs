defmodule BeamJQ.Verification.V11LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "sorting projects values without dropping duplicates" do
    termination_suffix(&BeamJQ.Ordering.sorted_values/1, ~LEAN"partial_fixpoint")

    law(sorted_projection_retains_duplicate_values(one, two, value),
      ensures: BeamJQ.Ordering.sorted_values([{one, value}, {two, value}]) === [value, value],
      proof: ~LEAN"""
      simp [«sorted_projection_retains_duplicate_values:ensures/3», Elixir.BeamJQ.Ordering.«sorted_values/1».eq_def, Erlang.erlang.«=:=/2»]
      """
    )
  end
end
