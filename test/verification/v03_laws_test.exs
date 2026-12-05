defmodule BeamJQ.Verification.V03LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "in retains the original lookup key" do
    law(verified_v03(container, slot),
      expects:
        BeamJQ.Resolver.in_filter(container, slot) ===
          {:bind, slot, :identity, {:pipe, container, {:has, {:variable, slot}}}},
      proof: ~LEAN"""
      simp [«verified_v03:ensures/2», Elixir.BeamJQ.Resolver.«in_filter/2», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
