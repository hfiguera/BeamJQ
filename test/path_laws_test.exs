defmodule BeamJQ.PathLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  import BeamJQ.Number, only: [is_numeric: 1]
  alias BeamJQ.{Decimal, Number, Object, Path, RuntimeError}
  alias BeamJQ.Evaluator.{Assignment, PublicArray}

  @compile {:no_warn_undefined, {PublicArray, :update, 4}}

  laws "object and array paths" do
    postlude("path_laws")

    # Cutoffs cover slices, array search, diagnostics, and decimal rounding.
    # A successful proof cannot reach a cutoff.
    cutoff(&Path.array_indexes/4)
    cutoff(&Path.slice_range/2)
    cutoff(&Decimal.rounded_arithmetic_value/3)
    cutoff(&Enum.slice/3)
    cutoff(&Enum.split/2)
    cutoff(&Enum.drop/2)
    cutoff(&Path.string_slice/2)
    cutoff(&RuntimeError.invalid_index/2)
    cutoff(&RuntimeError.invalid_path_update/2)

    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")
    termination_suffix(&List.duplicate/3, ~LEAN"partial_fixpoint")
    termination_suffix(&List.do_replace_at/3, ~LEAN"partial_fixpoint")
    termination_suffix(&Path.array_at_position/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Path.access/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Path.put/3, ~LEAN"partial_fixpoint")
    termination_suffix(&Path.walk/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Path.replace/3, ~LEAN"partial_fixpoint")
    termination_suffix(&Assignment.apply_paths/6, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.sibling_path?/4, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.valid_path?/2, ~LEAN"partial_fixpoint")

    law(reads_back(root, path, value),
      requires: valid_path?(root, path) and within_path_limit?(path),
      expects: read_back(root, path, value) === {:ok, value},
      proof: ~LEAN"""
      exact read_back_law root path value requires
      """
    )

    law(object_access_distinguishes_present_values_from_missing_keys(value),
      expects:
        {Path.access(%{"a" => value}, "a"), Path.access(%{"a" => value}, "b"),
         Path.access(nil, "a")} ===
          {{:ok, value}, {:ok, nil}, {:ok, nil}},
      proof: ~LEAN"""
      let a := Lynx.Term.bitstring ⟨#[97]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)
      let b := Lynx.Term.bitstring ⟨#[98]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)
      have untagged : Lynx.Term.getMapKeys [.atom "__struct__", .atom "fields"]
          (.map [(a, value)]) = [] := rfl
      have absent : Lynx.Term.getMapKeys [b] (.map [(a, value)]) = [] := rfl
      have present : Lynx.Term.getMapKeys [a] (.map [(a, value)]) = [value] := rfl
      dsimp only [a, b] at untagged absent present
      unfold «object_access_distinguishes_present_values_from_missing_keys:ensures/1»
      unfold Elixir.BeamJQ.Path.«access/2»
      simp [Elixir.Map.«get/2», Elixir.Map.«get/3», untagged, absent, present,
        Erlang.erlang.«=:=/2», Erlang.erlang.«is_binary/1», Erlang.erlang.«is_map/1»,
        Erlang.erlang.«is_list/1», Lynx.Except.andAlso, Lynx.Except.orElse]
      """
    )

    law(projected_field_matches_path_write(root, key),
      requires: is_binary(key) and valid_path?(root, [key]),
      expects:
        case Path.access(root, key) do
          {:ok, value} ->
            Path.update_field(root, key, &wrap_field/1) ===
              Path.set(root, {:array, [key]}, {:array, [value]})
        end,
      proof: ~LEAN"exact ⟨0, fun depth _ => projected_field_law depth root key requires⟩"
    )

    law(public_field_edit_converts_the_replacement(value, sibling),
      expects:
        case PublicArray.update(
               %{"a" => value, "b" => sibling},
               "a",
               &wrap_field/1,
               &unwrap_array/1
             ) do
          {:ok, updated} -> {Map.get(updated, "a"), Map.get(updated, "b")} === {[value], sibling}
        end,
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      let a := Lynx.Term.bitstring ⟨#[97]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)
      let b := Lynx.Term.bitstring ⟨#[98]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)
      let fields := [(b, sibling), (a, value)]
      have read : Elixir.BeamJQ.Path.«access/2» (.map fields) a =
          .ok (.tuple #[.atom "ok", value]) := by
        rw [Elixir.BeamJQ.Path.«access/2»]
        · rfl
        · simp
      have replaced : Lynx.Term.getMapKeys [a] (.map ((a, .list [value]) :: fields)) = [.list [value]] := rfl
      have untouched : Lynx.Term.getMapKeys [b] (.map ((a, .list [value]) :: fields)) = [sibling] := rfl
      dsimp only [fields, a, b] at read replaced untouched
      unfold Lynx.apply «public_field_edit_converts_the_replacement:ensures/2»
      simp [Elixir.BeamJQ.Evaluator.PublicArray.«update/4», read, «wrap_field/1», «unwrap_array/1»,
        Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3», replaced, untouched, Erlang.erlang.«=:=/2»]
      """
    )

    law(
      update_assignment_reaches_the_production_path_writer(root, path, value, deletions, source),
      requires: valid_path?(root, path) and within_path_limit?(path),
      expects:
        updated_path(root, {:array, path}, value, deletions, source) ===
          {{:ok, value}, deletions, source},
      proof: ~LEAN"exact actual_update_write_law root path value deletions source requires"
    )

    law(
      literal_assignment_visits_multiple_array_targets(
        first,
        second,
        third,
        fourth,
        value,
        source
      ),
      expects:
        Assignment.apply_paths(
          %{source: {[[0], [2], [-4]], source}},
          {:array, [first, second, third, fourth]},
          {:assign, value},
          [],
          &next_batch_target/1,
          &write_literal_target/5
        ) === {{:ok, {:array, [value, second, value, fourth]}, []}, {[], source}},
      proof: ~LEAN"exact literal_array_batch_law first second third fourth value source"
    )

    law(
      update_assignment_defers_deletion_and_reads_the_changed_root(
        first,
        second,
        third,
        value,
        source
      ),
      expects:
        Assignment.apply_paths(
          %{source: {[{[0], :halt}, {[1], [{:value, value}]}, {[-2], :current}], source}},
          {:array, [first, second, third]},
          :update,
          [],
          &next_batch_target/1,
          &update_observed_target/5
        ) === {{:ok, {:array, [first, value, third]}, [[0]]}, {[], source}},
      proof: ~LEAN"exact observed_update_batch_law first second third value source"
    )

    law(preserves_sibling(root, common_path, key, rest, sibling, value),
      requires:
        valid_sibling_paths?(root, common_path ++ [key | rest], common_path ++ [sibling]) and
          sibling_path?(root, common_path, key, sibling),
      expects:
        preserves_field?(root, common_path ++ [key | rest], common_path ++ [sibling], value),
      proof: ~LEAN"""
      exact preserves_sibling_law root common_path key rest sibling value requires
      """
    )
  end

  defp wrap_field(value), do: {:ok, {:array, [value]}}
  defp unwrap_array({:array, items}), do: items

  defp updated_path(root, path, value, deletions, source) do
    case Assignment.update(
           {[{:value, value}], %{source: source}},
           root,
           path,
           deletions,
           &observation/1,
           &Path.set/3
         ) do
      {{:ok, updated, deferred}, unread} -> {Path.get(updated, path), deferred, unread}
      other -> other
    end
  end

  defp observation(result), do: result

  defp next_batch_target(%{source: {[], _unread}} = scan), do: {:halt, scan}

  defp next_batch_target(%{source: {[path | rest], unread}} = scan) do
    {[{:value, path}], %{scan | source: {rest, unread}}}
  end

  defp write_literal_target(root, path, {:assign, value}, deletions, %{source: source}) do
    Assignment.write_literal(root, path, value, deletions, source)
  end

  defp update_observed_target(root, {path, output}, :update, deletions, %{source: source}) do
    Assignment.update_path(
      root,
      path,
      deletions,
      source,
      &{observed_output(output, &1), %{source: source}},
      &observation/1
    )
  end

  defp observed_output(:current, current), do: [{:value, current}]
  defp observed_output(output, _current), do: output

  test "mixed path laws admit array growth and negative indices" do
    row = %Object{fields: %{"id" => 1, "name" => "old"}, reverse_keys: ["name", "id"]}
    root = %Object{fields: %{"rows" => {:array, [row, row]}}, reverse_keys: ["rows"]}

    assert reads_back(nil, ["rows", Decimal.new("3", 3), "name"], "new")
    assert reads_back(root, ["rows", -1, "name"], "new")
    assert preserves_sibling(root, ["rows"], 0, ["name"], -1, "new")
    assert preserves_sibling(root, ["rows"], 4, ["name"], 0, "new")
    assert preserves_sibling(root, ["rows", -1], "name", [], "id", "new")
  end

  defp valid_path?(_root, []), do: true

  defp valid_path?(root, [key | rest]) do
    case path_child(root, key) do
      {:ok, child} -> valid_path?(child, rest)
      _invalid -> false
    end
  end

  defp valid_path?(_root, _path), do: false

  defp path_child(root, key) do
    if is_binary(key) do
      object_child(root, key)
    else
      case numeric_key?(key) do
        true -> array_child(root, key)
        false -> :invalid
      end
    end
  end

  defp numeric_key?(key), do: is_numeric(key)

  defp object_child(root, key) do
    case root do
      nil ->
        {:ok, nil}

      %Object{fields: fields, reverse_keys: _keys}
      when is_map(fields) and not is_map_key(fields, :__struct__) ->
        {:ok, Map.get(fields, key)}

      _other ->
        :invalid
    end
  end

  defp array_child(root, key) do
    case Path.index(key) do
      index when is_integer(index) ->
        position = slot(index, length(array_items(root)))
        if position >= 0 and position <= 536_870_911, do: Path.access(root, key), else: :invalid

      _invalid ->
        :invalid
    end
  end

  defp array_items(nil), do: []
  defp array_items({:array, items}), do: items
  defp array_items(items), do: items

  defp slot(index, size), do: if(index < 0, do: size + index, else: index)

  defp sibling_path?(root, [head | rest], key, sibling) do
    case path_child(root, head) do
      {:ok, child} -> sibling_path?(child, rest, key, sibling)
      _invalid -> false
    end
  end

  defp sibling_path?(root, [], key, sibling), do: distinct_sibling?(root, key, sibling)
  defp sibling_path?(_root, _path, _key, _sibling), do: false

  defp distinct_sibling?(root, key, sibling) do
    if is_binary(key) do
      is_binary(sibling) and sibling !== key
    else
      numeric_key?(sibling) and distinct_array_sibling?(root, key, sibling)
    end
  end

  defp distinct_array_sibling?(root, key, sibling) do
    case {Path.index(key), Path.index(sibling)} do
      {index, sibling_index} when is_integer(index) and is_integer(sibling_index) ->
        size = length(array_items(root))
        position = slot(index, size)

        # A negative sibling selector is stable only when the write doesn't grow the array.
        (sibling_index >= 0 or position < size) and slot(sibling_index, size) !== position

      _invalid ->
        false
    end
  end

  defp within_path_limit?(path), do: length(path) <= 10_000

  defp read_back(root, path, value) do
    with {:ok, updated} <- Path.set(root, {:array, path}, value),
         do: Path.get(updated, {:array, path})
  end

  defp valid_sibling_paths?(root, write_path, sibling_path) do
    valid_path?(root, write_path) and within_path_limit?(write_path) and
      within_path_limit?(sibling_path)
  end

  defp preserves_field?(root, write_path, sibling_path, value) do
    with {:ok, original} <- Path.get(root, {:array, sibling_path}),
         {:ok, updated} <- Path.set(root, {:array, write_path}, value),
         {:ok, preserved} <- Path.get(updated, {:array, sibling_path}) do
      original === preserved
    end
  end
end
