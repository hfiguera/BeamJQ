defmodule BeamJQ.Verification.E11LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @compile {:no_warn_undefined, {BeamJQ.Pattern, :field_source, 2}}
  laws "computed destructuring field input" do
    law(computed_pattern_key_runs_on_its_parent(parent, key),
      expects:
        BeamJQ.Pattern.field_source(parent, key) ===
          {:pipe, {:variable, parent}, {:index, :identity, key, false}},
      proof: ~LEAN"""
      simp [«computed_pattern_key_runs_on_its_parent:ensures/2», Elixir.BeamJQ.Pattern.«field_source/2», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
