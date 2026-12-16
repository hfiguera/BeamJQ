defmodule BeamJQ.Verification.C12LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "from_entries lowering preserves key alias and value presence rules" do
    law(entry_conversion_keeps_order_and_tests_value_presence(slot),
      ensures:
        BeamJQ.Resolver.from_entries_filter(slot) ===
          {:pipe,
           {:array,
            {:pipe, :iterate,
             {:object,
              [
                {{:alternative, {:access, "key"},
                  {:alternative, {:access, "Key"},
                   {:alternative, {:access, "name"}, {:access, "Name"}}}},
                 {:conditional, {:has, {:literal, "value"}}, {:access, "value"},
                  {:access, "Value"}}}
              ]}}},
           {:alternative, BeamJQ.Resolver.add_filter(:iterate, slot),
            {:literal, %BeamJQ.Object{}}}},
      proof: ~LEAN"""
      simp [«entry_conversion_keeps_order_and_tests_value_presence:ensures/1», Elixir.BeamJQ.Resolver.«from_entries_filter/1», Elixir.BeamJQ.Resolver.«map_filter/1», Elixir.BeamJQ.Resolver.«add_filter/2», Erlang.erlang.«=:=/2»]
      all_goals exact Lynx.Term.compareExact_self _
      """
    )
  end
end
