defmodule BeamJQ.Verification.N11LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Assignment

  laws "compound assignment operator frames" do
    law(arithmetic_updates_embed_the_produced_operand(value),
      expects:
        {Assignment.compound_update(:subtract, value),
         Assignment.compound_update(:multiply, value), Assignment.compound_update(:divide, value),
         Assignment.compound_update(:remainder, value)} ===
          {{:binary, :subtract, :identity, {:literal, value}},
           {:binary, :multiply, :identity, {:literal, value}},
           {:binary, :divide, :identity, {:literal, value}},
           {:binary, :remainder, :identity, {:literal, value}}},
      proof: ~LEAN"""
      simp [«arithmetic_updates_embed_the_produced_operand:ensures/1», Elixir.BeamJQ.Evaluator.Assignment.«compound_update/2», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
