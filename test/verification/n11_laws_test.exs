defmodule BeamJQ.Verification.N11LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "compound assignment operator frames" do
    law(verified_n11(value),
      expects:
        {BeamJQ.Evaluator.Assignment.compound_update(:subtract, value),
         BeamJQ.Evaluator.Assignment.compound_update(:multiply, value),
         BeamJQ.Evaluator.Assignment.compound_update(:divide, value),
         BeamJQ.Evaluator.Assignment.compound_update(:remainder, value)} ===
          {{:binary, :subtract, :identity, {:literal, value}},
           {:binary, :multiply, :identity, {:literal, value}},
           {:binary, :divide, :identity, {:literal, value}},
           {:binary, :remainder, :identity, {:literal, value}}},
      proof: ~LEAN"""
      simp [«verified_n11:ensures/1», Elixir.BeamJQ.Evaluator.Assignment.«compound_update/2», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
