defmodule BeamJQ.CollectionTransformLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Resolver, Value}

  laws "ordered entries and array reversal" do
    postlude("collection_transform_laws")

    law(to_entries_uses_one_binding_for_the_key_and_lookup(slot),
      ensures:
        Resolver.to_entries_filter(slot) ===
          {:array,
           {:bind, slot, {:pipe, :keys_unsorted, :iterate},
            {:object,
             [
               {{:literal, "key"}, {:variable, slot}},
               {{:literal, "value"}, {:index, :identity, {:variable, slot}, false}}
             ]}}},
      proof: ~LEAN"""
      simp [«to_entries_uses_one_binding_for_the_key_and_lookup:ensures/1»,
        Elixir.BeamJQ.Resolver.«to_entries_filter/1», Erlang.erlang.«=:=/2»]
      """
    )

    law(reverse_uses_the_array_elements_in_reverse_order(first, second, third),
      ensures:
        Value.reverse_array({:array, [first, second, third]}) ===
          {:ok, {:array, [third, second, first]}},
      proof: ~LEAN"exact reverse_example first second third"
    )

    law(reverse_preserves_the_empty_array_and_defers_other_types(other),
      requires: not is_tuple(other),
      ensures:
        Value.reverse_array({:array, []}) === {:ok, {:array, []}} and
          Value.reverse_array(other) === :fallback,
      proof:
        ~LEAN"cases other <;> simp [«reverse_preserves_the_empty_array_and_defers_other_types:requires/1», Erlang.erlang.«is_tuple/1», Erlang.erlang.«not/1», Lynx.Term.true, Lynx.Term.false] at requires <;> rfl"
    )
  end
end
