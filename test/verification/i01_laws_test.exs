defmodule BeamJQ.Verification.I01LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @compile {:no_warn_undefined, {BeamJQ.Modules, :dependency_alias, 1}}
  laws "module dependency alias classification" do
    law(dependency_metadata_preserves_alias_and_mode(alias_name),
      expects:
        {BeamJQ.Modules.dependency_alias(:include),
         BeamJQ.Modules.dependency_alias({:namespace, alias_name}),
         BeamJQ.Modules.dependency_alias({:data, alias_name})} ===
          {{nil, false}, {alias_name, false}, {alias_name, true}},
      proof: ~LEAN"""
      simp [«dependency_metadata_preserves_alias_and_mode:ensures/1», Elixir.BeamJQ.Modules.«dependency_alias/1», Erlang.erlang.«==/2», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
