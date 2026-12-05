defmodule BeamJQ.Verification.N09LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @compile {:no_warn_undefined, {BeamJQ.ObjectDeletion, :slot_edit, 3}}
  laws "deletion planner signed slot dispatch" do
    law(single_alias_edits_and_conflicting_slots(plan),
      expects:
        {BeamJQ.ObjectDeletion.slot_edit(%{0 => %{key: plan}}, 0, -2),
         BeamJQ.ObjectDeletion.slot_edit(%{-2 => %{key: plan}}, 0, -2),
         BeamJQ.ObjectDeletion.slot_edit(%{0 => :remove, -2 => %{key: :remove}}, 0, -2)} ===
          {%{key: plan}, %{key: plan}, :fallback},
      proof: ~LEAN"""
      simp [«single_alias_edits_and_conflicting_slots:ensures/1», Elixir.BeamJQ.ObjectDeletion.«slot_edit/3», Elixir.Map.«get/2», Elixir.Map.«get/3», Lynx.Term.getMapKeys, Erlang.erlang.«=:=/2»]
      """
    )
  end
end
