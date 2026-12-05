defmodule BeamJQ.ResolverScopeLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Resolver

  @compile {:no_warn_undefined, {Resolver, :resolve_name, 3}}

  laws "source name resolution priority" do
    law(lexical_bindings_take_precedence_over_constants(slot, constant),
      expects:
        Resolver.resolve_name("x", %{"x" => slot}, %{"x" => constant}) ===
          {:ok, {:variable, slot}},
      proof: ~LEAN"""
      simp [«lexical_bindings_take_precedence_over_constants:ensures/2»,
        Elixir.BeamJQ.Resolver.«resolve_name/3», Erlang.erlang.«=:=/2», Lynx.Term.getMapKeys]
      """
    )

    law(constants_are_returned_as_literals_in_an_empty_lexical_scope(constant),
      expects:
        Resolver.resolve_name("x", %{}, %{"x" => constant}) === {:ok, {:literal, constant}},
      proof: ~LEAN"""
      simp [«constants_are_returned_as_literals_in_an_empty_lexical_scope:ensures/1»,
        Elixir.BeamJQ.Resolver.«resolve_name/3», Erlang.maps.«find/2», Lynx.Term.mapLookup,
        Erlang.erlang.«=:=/2», Lynx.Term.getMapKeys]
      """
    )

    law(unbound_binary_names_receive_the_variable_diagnostic(),
      expects: Resolver.resolve_name("missing", %{}, %{}) === {:error, "$missing is not defined"},
      proof: ~LEAN"cbv"
    )
  end
end
