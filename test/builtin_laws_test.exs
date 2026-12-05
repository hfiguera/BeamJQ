defmodule BeamJQ.BuiltinLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Builtins, Resolver}

  @compile {:no_warn_undefined, {Resolver, :direct_builtin, 1}}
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
    law(date_aliases_and_path_overloads_are_registered(),
      expects:
        :lists.member("fromdate/0", Builtins.signatures()) and
          :lists.member("todate/0", Builtins.signatures()) and
          :lists.member("paths/0", Builtins.signatures()) and
          :lists.member("paths/1", Builtins.signatures()) and
          not :lists.member("fromdate/1", Builtins.signatures()),
      proof: ~LEAN"set_option cbv.maxSteps 2000000 in cbv"
    )

    law(date_definition_lookup_uses_the_name_and_arity(),
      expects:
        {Builtins.fetch({"fromdate", 0}), Builtins.fetch({"todate", 0}),
         Builtins.fetch({"fromdate", 1})} ===
          {{:ok, "def fromdate: fromdateiso8601; ."}, {:ok, "def todate: todateiso8601; ."},
           :error},
      proof: ~LEAN"cbv"
    )
  end

  laws "complete pinned builtin inventory and configuration routes",
    options: [maxRecDepth: 12_000, maxHeartbeats: 3_000_000] do
    law(exported_signatures_match_the_pinned_jq_inventory(),
      expects: Builtins.signatures() === @reference_signatures,
      proof: ~LEAN"""
      unfold «exported_signatures_match_the_pinned_jq_inventory:ensures/0»
        Elixir.BeamJQ.Builtins.«signatures/0»
      exact Erlang.erlang.«=:=/2_self» _
      """
    )

    law(configuration_predicates_are_registered_only_at_zero_arity(),
      expects:
        {Resolver.direct_builtin({"have_decnum", 0}),
         Resolver.direct_builtin({"have_literal_numbers", 0}),
         Resolver.direct_builtin({"have_decnum", 1}),
         Resolver.direct_builtin({"have_literal_numbers", 1})} ===
          {{:ok, {:literal, true}}, {:ok, {:literal, true}}, :error, :error},
      proof: ~LEAN"set_option cbv.maxSteps 2000000 in cbv"
    )
  end
end
