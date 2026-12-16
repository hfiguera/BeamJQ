defmodule BeamJQ.ResolverScopeLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Resolver

  laws "fixed environment resolution" do
    cutoff(&System.get_env/0)
    cutoff(&String.contains?/2)
    cutoff(&Map.put_new_lazy/3)
    cutoff(&Map.keys/1)

    law(empty_environment_replaces_both_readers(filter, source),
      ensures:
        Resolver.environment(%{}, %{}, filter, source) ===
          {%{"ENV" => %BeamJQ.Object{}}, {:literal, %BeamJQ.Object{}}},
      proof: ~LEAN"cbv"
    )
  end

  laws "source name resolution priority", options: [maxRecDepth: 4096] do
    law(lexical_bindings_take_precedence_over_constants(slot, constant),
      ensures:
        Resolver.resolve_name("x", %{"x" => slot}, %{"x" => constant}) ===
          {:ok, {:variable, slot}},
      proof: ~LEAN"""
      simp [«lexical_bindings_take_precedence_over_constants:ensures/2»,
        Elixir.BeamJQ.Resolver.«resolve_name/3», Erlang.erlang.«=:=/2», Lynx.Term.getMapKeys]
      """
    )

    law(constants_are_returned_as_literals_in_an_empty_lexical_scope(constant),
      ensures:
        Resolver.resolve_name("x", %{}, %{"x" => constant}) === {:ok, {:literal, constant}},
      proof: ~LEAN"""
      simp [«constants_are_returned_as_literals_in_an_empty_lexical_scope:ensures/1»,
        Elixir.BeamJQ.Resolver.«resolve_name/3», Erlang.maps.«find/2», Lynx.Term.mapLookup,
        Erlang.erlang.«=:=/2», Lynx.Term.getMapKeys]
      """
    )

    law(unbound_binary_names_receive_the_variable_diagnostic(name),
      requires: is_binary(name),
      ensures:
        Resolver.resolve_name(name, %{}, %{}) === {:error, "$" <> name <> " is not defined"},
      proof: ~LEAN"""
      cases name <;> simp [«unbound_binary_names_receive_the_variable_diagnostic:requires/1», Erlang.erlang.«is_binary/1», Lynx.Term.true, Lynx.Term.false] at requires
      rename_i bytes bits valid
      by_cases aligned : bits = 0
      case neg => simp [aligned] at requires
      subst bits
      obtain ⟨data⟩ := bytes
      have dollar : Lynx.Term.Bitstring.integerSegment (.integer 36) (.integer 8) 1 false =
          .ok (.bitstring ⟨#[36]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := rfl
      have suffix : Lynx.Term.Bitstring.integerSegment (.integer 168292273757215529182978088226415972) (.integer 120) 1 false =
          .ok (.bitstring ⟨#[32,105,115,32,110,111,116,32,100,101,102,105,110,101,100]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := rfl
      have joined (left right : Array UInt8) :
          Lynx.Term.Bitstring.append (.bitstring ⟨left⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
            (.bitstring ⟨right⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
          .ok (.bitstring ⟨(left.toList ++ right.toList).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) := by
        simpa using Lynx.Term.Bitstring.append_bytes left.toList right.toList
      simp [«unbound_binary_names_receive_the_variable_diagnostic:ensures/1», Elixir.BeamJQ.Resolver.«resolve_name/3», Lynx.Term.getMapKeys, Lynx.Term.mapLookup,
        Erlang.maps.«find/2», dollar, suffix, joined, Lynx.Term.Bitstring.binarySegment_aligned, Except.bind, Erlang.erlang.«=:=/2»]
      """
    )
  end
end
