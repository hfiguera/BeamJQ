defmodule BeamJQ.Verification.N03LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "path provenance after unrelated values" do
    termination_suffix(&BeamJQ.Evaluator.Navigation.track/4, ~LEAN"partial_fixpoint")

    law(unrelated_values_cannot_extend_the_active_path(keys, added, result, mode),
      expects:
        {BeamJQ.Evaluator.Navigation.track({keys, :original, mode}, :other, [added], result),
         BeamJQ.Evaluator.Navigation.track(nil, :other, [added], result)} ===
          {{keys, :original, mode}, nil},
      proof: ~LEAN"""
      simp [«unrelated_values_cannot_extend_the_active_path:ensures/4», Elixir.BeamJQ.Evaluator.Navigation.«track/4».eq_def, Erlang.erlang.«=:=/2»]
      """
    )
  end
end
