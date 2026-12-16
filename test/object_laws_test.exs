defmodule BeamJQ.ObjectLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Object, RuntimeError, Value}

  # Object.keys/1 reverses this list, so prepending here appends to the exposed order.
  laws "ordered object writes" do
    law(replace_preserves_order(fields, reverse_keys, key, value),
      requires: is_map(fields) and is_map_key(fields, key),
      ensures:
        put_fields_and_order(fields, reverse_keys, key, value) ===
          {Map.put(fields, key, value), reverse_keys},
      proof: ~LEAN"""
      cases fields <;>
        simp [«replace_preserves_order:requires/4», Erlang.erlang.«is_map/1»] at requires
      simp [«replace_preserves_order:ensures/4», «put_fields_and_order/4»,
        Elixir.BeamJQ.Object.«put/3», Lynx.Term.getMapKeys, Lynx.Term.mapLookup, Lynx.Term.mapPut,
        Lynx.Term.isMember, Erlang.erlang.«is_map/1», Erlang.maps.«put/3»,
        Erlang.maps.«update/3», requires]
      """
    )

    law(insert_appends_once(fields, reverse_keys, key, value),
      requires:
        is_map(fields) and not is_map_key(fields, key) and not :lists.member(key, reverse_keys),
      ensures:
        put_fields_and_order(fields, reverse_keys, key, value) ===
          {Map.put(fields, key, value), [key | reverse_keys]},
      proof: ~LEAN"""
      cases fields <;>
        simp [«insert_appends_once:requires/4», Erlang.erlang.«is_map/1»] at requires
      obtain ⟨present, check, negated⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp requires.1
      have missing : present = Lynx.Term.false := by
        unfold Erlang.erlang.«not/1» at negated
        split at negated <;> simp_all [Lynx.Term.false, Lynx.Term.true]
      simp [«insert_appends_once:ensures/4», «put_fields_and_order/4»,
        Elixir.BeamJQ.Object.«put/3», Lynx.Term.getMapKeys, Lynx.Term.mapLookup, Lynx.Term.mapPut,
        Lynx.Term.isMember, Erlang.erlang.«is_map/1», Erlang.maps.«put/3»,
        Erlang.maps.«update/3», check, missing]
      """
    )
  end

  laws "ordered object enumeration" do
    postlude("object_entry_laws")
    cutoff(&Value.keys/1)
    cutoff(&Enumerable.reduce/3)
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)

    law(keys_unsorted_follows_insertion_order(first, second),
      ensures:
        Value.keys_unsorted(%Object{
          fields: %{"z" => first, "a" => second},
          reverse_keys: ["a", "z"]
        }) === {:ok, {:array, ["z", "a"]}},
      proof: ~LEAN"exact ordered_key_law first second"
    )
  end

  # Lynx models :lists.sort/1 directly. Translate the installed OTP implementation
  # under a separate name as well, so the run splitter and merge proofs still
  # check the exact implementation used by this toolchain.
  @compile {:no_warn_undefined, :beamjq_otp_lists}
  setup context do
    if context[:otp_sort], do: load_otp_sort(context.tmp_dir)
    :ok
  end

  defp load_otp_sort(dir) do
    {:ok, {:lists, [abstract_code: {:raw_abstract_v1, forms}]}} =
      :beam_lib.chunks(:code.which(:lists), [:abstract_code])

    forms =
      Enum.map(forms, fn
        {:attribute, line, :module, :lists} -> {:attribute, line, :module, :beamjq_otp_lists}
        form -> form
      end)

    {:ok, :beamjq_otp_lists, beam} = :compile.forms(forms, [:debug_info])
    file = Path.join(dir, "beamjq_otp_lists.beam")
    File.write!(file, beam)

    {:module, :beamjq_otp_lists} =
      :code.load_binary(:beamjq_otp_lists, String.to_charlist(file), beam)

    on_exit(fn -> :code.delete(:beamjq_otp_lists) end)
  end

  @tag :otp_sort
  @tag :tmp_dir
  laws "sorted object keys" do
    postlude("sorted_key_laws")
    cutoff(&RuntimeError.invalid_keys/1)
    cutoff(&Value.array_keys/3)
    cutoff(&Enum.sort/2)

    termination_suffix(&:beamjq_otp_lists.sort_1/3, ~LEAN"partial_fixpoint")
    termination_suffix(&:beamjq_otp_lists.split_1/5, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:beamjq_otp_lists.split_2/5, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:beamjq_otp_lists.mergel/2, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:beamjq_otp_lists.merge2_1/4, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:beamjq_otp_lists.rmerge2_1/4, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:beamjq_otp_lists.merge3_1/6, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&:beamjq_otp_lists.rmerge3_1/6, ~LEAN"partial_fixpoint", recur: true)

    law(otp_sort_preserves_singleton(value),
      ensures: :beamjq_otp_lists.sort([value]) === [value],
      proof: ~LEAN"exact Erlang.erlang.«=:=/2_self» _"
    )

    law(object_keys_sort_text_independently_of_the_values(first, second),
      ensures:
        Value.keys(%Object{fields: %{"é" => first, "a" => second}, reverse_keys: ["a", "é"]}) ===
          {:ok, {:array, ["a", "é"]}},
      proof: ~LEAN"exact sorted_key_law first second"
    )
  end

  laws "array keys" do
    postlude("array_key_laws")
    cutoff(&RuntimeError.invalid_keys/1)
    cutoff(&Enum.sort/1)
    cutoff(&Enum.map/2)
    termination_suffix(&Value.array_keys/3, ~LEAN"partial_fixpoint")

    law(array_keys_visit_every_position(first, second, third),
      ensures:
        {Value.keys({:array, [first, second, third]}),
         Value.keys_unsorted([first, second, third]), Value.keys([])} ===
          {{:ok, {:array, [{:number, 0}, {:number, 1}, {:number, 2}]}},
           {:ok, {:array, [{:number, 0}, {:number, 1}, {:number, 2}]}}, {:ok, {:array, []}}},
      proof: ~LEAN"exact array_keys_law first second third"
    )
  end

  defp put_fields_and_order(fields, reverse_keys, key, value) do
    object = %Object{fields: fields, reverse_keys: reverse_keys}
    %Object{fields: updated_fields, reverse_keys: updated_keys} = Object.put(object, key, value)
    {updated_fields, updated_keys}
  end
end
