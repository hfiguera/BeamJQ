defmodule BeamJQ.Verification.C10LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "recurse keeps the original child for a true condition" do
    law(verified_c10(step, condition),
      expects:
        BeamJQ.Resolver.recurse_filter(step, condition) ===
          {:recurse, {:pipe, step, {:conditional, condition, :identity, :empty}}},
      proof: ~LEAN"""
      simp [«verified_c10:ensures/2», Elixir.BeamJQ.Resolver.«recurse_filter/2», Elixir.BeamJQ.Resolver.«select_filter/1», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
