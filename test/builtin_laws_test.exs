defmodule BeamJQ.BuiltinLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Builtins, Resolver}

  # The pinned jq executable emits this ordered inventory with -nr 'builtins[]'.
  @external_resource Path.join(__DIR__, "fixtures/jq-1.8.2-builtins.txt")
  @reference_signatures @external_resource |> File.read!() |> String.split("\n", trim: true)

  test "every signature from the pinned inventory resolves at its declared arity" do
    assert Builtins.signatures() == @reference_signatures

    for signature <- @reference_signatures do
      [name, count] = String.split(signature, "/")

      filter =
        case String.to_integer(count) do
          0 -> name
          arity -> name <> "(" <> Enum.map_join(1..arity, ";", fn _ -> "null" end) <> ")"
        end

      assert {:ok, _program} = BeamJQ.compile(filter), signature
    end
  end

  test "resolution rejects unregistered arities and names" do
    assert {:error, "range/4 is not defined"} = BeamJQ.compile("range(0; 1; 2; 3)")
    assert {:error, "select/0 is not defined"} = BeamJQ.compile("select")
    assert {:error, "no_such_filter/0 is not defined"} = BeamJQ.compile("no_such_filter")
  end

  laws "builtin signatures and definition lookup",
    options: [maxRecDepth: 12_000, maxHeartbeats: 3_000_000] do
    law(date_aliases_and_path_overloads_are_registered(arity),
      requires: arity in [0, 1, 2],
      ensures:
        (
          {from, to, paths} =
            case arity do
              0 -> {"fromdate/0", "todate/0", "paths/0"}
              1 -> {"fromdate/1", "todate/1", "paths/1"}
              2 -> {"fromdate/2", "todate/2", "paths/2"}
            end

          signatures = Builtins.signatures()

          {:lists.member(from, signatures), :lists.member(to, signatures),
           :lists.member(paths, signatures)} ===
            {arity == 0, arity == 0, arity < 2}
        ),
      proof: ~LEAN"""
      have choices : arity = .integer 0 ∨ arity = .integer 1 ∨ arity = .integer 2 := by
        simp [«date_aliases_and_path_overloads_are_registered:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl | rfl <;> (set_option cbv.maxSteps 2000000 in cbv)
      """
    )

    law(date_definition_lookup_uses_the_name_and_arity(arity),
      requires: arity in [0, 1, 2],
      ensures:
        {Builtins.fetch({"fromdate", arity}), Builtins.fetch({"todate", arity})} ===
          if(arity == 0,
            do:
              {{:ok, "def fromdate: fromdateiso8601; ."}, {:ok, "def todate: todateiso8601; ."}},
            else: {:error, :error}
          ),
      proof: ~LEAN"""
      have choices : arity = .integer 0 ∨ arity = .integer 1 ∨ arity = .integer 2 := by
        simp [«date_definition_lookup_uses_the_name_and_arity:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl | rfl <;> cbv
      """
    )
  end

  laws "complete pinned builtin inventory and configuration routes",
    options: [maxRecDepth: 12_000, maxHeartbeats: 3_000_000] do
    law(exported_signatures_match_the_pinned_jq_inventory(signature),
      ensures:
        Builtins.signatures() === @reference_signatures and
          :lists.member(signature, Builtins.signatures()) ===
            :lists.member(signature, @reference_signatures),
      proof: ~LEAN"""
      unfold «exported_signatures_match_the_pinned_jq_inventory:ensures/1» Elixir.BeamJQ.Builtins.«signatures/0»
      simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
      have inventory (items : List Lynx.Term) :
          Lynx.Except.andAlso (Erlang.erlang.«=:=/2» (.list items) (.list items)) (do
            let actual ← Erlang.lists.«member/2» signature (.list items)
            let expected ← Erlang.lists.«member/2» signature (.list items)
            Erlang.erlang.«=:=/2» actual expected) = .ok Lynx.Term.true := by
        simp [Erlang.erlang.«=:=/2»]
      exact inventory _
      """
    )

    law(configuration_predicates_are_registered_only_at_zero_arity(arity),
      requires: arity in [0, 1, 2],
      ensures:
        {Resolver.direct_builtin({"have_decnum", arity}),
         Resolver.direct_builtin({"have_literal_numbers", arity})} ===
          if(arity == 0,
            do: {{:ok, {:literal, true}}, {:ok, {:literal, true}}},
            else: {:error, :error}
          ),
      proof: ~LEAN"""
      have choices : arity = .integer 0 ∨ arity = .integer 1 ∨ arity = .integer 2 := by
        simp [«configuration_predicates_are_registered_only_at_zero_arity:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl | rfl <;> (set_option cbv.maxSteps 2000000 in cbv)
      """
    )
  end
end
