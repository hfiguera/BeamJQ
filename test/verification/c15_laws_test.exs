defmodule BeamJQ.Verification.C15LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "iterables and scalars use complementary type tests" do
    law(type_selectors_use_complementary_guards(),
      ensures:
        {BeamJQ.Resolver.container_selector_filter(:iterables),
         BeamJQ.Resolver.container_selector_filter(:scalars)} ===
          {{:conditional,
            {:pipe, :type,
             {:conditional, {:binary, :eq, :identity, {:literal, "array"}}, {:literal, true},
              {:pipe, {:binary, :eq, :identity, {:literal, "object"}}, :truthy}}}, :identity,
            :empty},
           {:conditional,
            {:pipe, :type,
             {:conditional, {:binary, :neq, :identity, {:literal, "array"}},
              {:pipe, {:binary, :neq, :identity, {:literal, "object"}}, :truthy},
              {:literal, false}}}, :identity, :empty}},
      proof: ~LEAN"""
      simp [«type_selectors_use_complementary_guards:ensures/0», Elixir.BeamJQ.Resolver.«container_selector_filter/1», Elixir.BeamJQ.Resolver.«select_filter/1», Erlang.erlang.«=:=/2»]
      all_goals exact Lynx.Term.compareExact_self _
      """
    )
  end
end
