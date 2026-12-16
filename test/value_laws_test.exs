defmodule BeamJQ.ValueLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Decimal, JSON, Number, Object, RuntimeError, Value}

  laws "value classification, length, and presence" do
    postlude("value_laws")
    cutoff(&RuntimeError.invalid_type/2)
    cutoff(&RuntimeError.from_value/1)
    cutoff(&RuntimeError.invalid_has/2)
    cutoff(&RuntimeError.invalid_length/1)
    cutoff(&RuntimeError.invalid_codepoint/1)
    cutoff(&Decimal.rounded_arithmetic_value/3)
    cutoff(&JSON.encode/1)
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Value.trim_left/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Value.trailing_whitespace/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Value.has_index?/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Value.implode_chunks/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Value.drop_codepoints/2, ~LEAN"partial_fixpoint")

    law(slices_complete_utf8_scalars(),
      ensures:
        {Value.utf8_size("Aé\u0301🙂Z"), Value.utf8_slice("Aé\u0301🙂Z", 1, 4),
         Value.utf8_slice("Aé\u0301🙂Z", 2, 2)} === {5, "é\u0301🙂", ""},
      proof: ~LEAN"exact utf8_slice_example"
    )

    law(boolean_conversion_accepts_both_boolean_strings(),
      ensures: {Value.toboolean("true"), Value.toboolean("false")} === {{:ok, true}, {:ok, false}}
    )

    law(ltrim_preserves_the_empty_binary(),
      ensures: Value.trim(:left, "") === {:ok, ""},
      proof: ~LEAN"exact leading_trim_law"
    )

    law(rtrim_and_trim_preserve_the_empty_binary(),
      ensures: {Value.trim(:right, ""), Value.trim(:both, "")} === {{:ok, ""}, {:ok, ""}},
      proof: ~LEAN"exact trailing_trim_law"
    )

    law(boolean_conversion_reports_the_invalid_value(value),
      requires:
        value !== "true" and value !== "false" and
          is_map(RuntimeError.invalid_type(value, "cannot be parsed as a boolean")),
      ensures:
        Value.toboolean(value) ===
          {:error, RuntimeError.invalid_type(value, "cannot be parsed as a boolean")},
      proof: ~LEAN"exact invalid_boolean_conversion_law value requires"
    )

    law(null_has_no_fields_or_indices(key),
      ensures: Value.has(nil, key) === {:ok, false},
      proof: ~LEAN"simp [«null_has_no_fields_or_indices:ensures/1», Elixir.BeamJQ.Value.«has/2»]"
    )

    law(join_text_leaves_strings_as_they_are(text),
      requires: is_binary(text),
      ensures: Value.join_value(text) === text,
      proof: ~LEAN"exact join_converts_string_law text requires"
    )

    law(join_text_uses_empty_text_for_null(),
      ensures: Value.join_value(nil) === ""
    )

    law(join_text_keeps_tagged_arrays_for_addition(items),
      ensures: Value.join_value({:array, items}) === {:array, items},
      proof: ~LEAN"""
      unfold «join_text_keeps_tagged_arrays_for_addition:ensures/1»
      let tagged := Lynx.Term.tuple #[.atom "array", items]
      change Erlang.erlang.«=:=/2» tagged tagged = _
      simp [Erlang.erlang.«=:=/2»]
      """
    )

    law(length_matches_exploded_scalars(codepoint),
      requires:
        is_integer(codepoint) and codepoint >= 0 and codepoint <= 0x10FFFF and
          (codepoint < 0xD800 or codepoint > 0xDFFF),
      ensures:
        case Value.explode(<<codepoint::utf8>>) do
          {:ok, {:array, points}} ->
            Value.length(<<codepoint::utf8>>) === {:ok, {:number, Kernel.length(points)}}
        end,
      proof: ~LEAN"exact string_length_law codepoint requires"
    )

    law(object_length_counts_stored_fields(fields, order),
      requires: is_map(fields),
      ensures:
        Value.length(%Object{fields: fields, reverse_keys: order}) ===
          {:ok, {:number, map_size(fields)}},
      proof: ~LEAN"exact ordered_object_length_law fields order requires"
    )

    law(explode_accepts_the_empty_binary(),
      ensures: Value.explode("") === {:ok, {:array, []}},
      proof: ~LEAN"exact explode_empty_law"
    )

    law(split_with_an_empty_separator_keeps_separate_unicode_scalars(),
      ensures:
        {Value.split("éé💡", ""), Value.split("", "")} ===
          {{:ok, {:array, ["e", "́", "é", "💡"]}}, {:ok, {:array, []}}},
      proof: ~LEAN"cbv"
    )

    law(explode_decodes_a_utf8_scalar(codepoint),
      requires:
        is_integer(codepoint) and codepoint >= 0 and codepoint <= 0x10FFFF and
          (codepoint < 0xD800 or codepoint > 0xDFFF),
      ensures: Value.explode(<<codepoint::utf8>>) === {:ok, {:array, [{:number, codepoint}]}},
      proof: ~LEAN"exact explode_scalar_law codepoint requires"
    )

    law(implode_reverses_explode_for_a_utf8_scalar(codepoint),
      requires:
        is_integer(codepoint) and codepoint >= 0 and codepoint <= 0x10FFFF and
          (codepoint < 0xD800 or codepoint > 0xDFFF),
      ensures:
        (
          bytes = <<codepoint::utf8>>
          {:ok, codepoints} = Value.explode(bytes)
          Value.implode(codepoints) === {:ok, bytes}
        ),
      proof: ~LEAN"exact implode_explode_scalar_law codepoint requires"
    )

    law(implode_builds_ordered_utf8_chunks(),
      ensures:
        Value.implode_chunks([
          {:number, 65.0},
          {:number, 233.9},
          {:number, 55_296.0},
          {:number, :positive_infinity},
          {:number, -0.5},
          {:number, 128_512.0}
        ]) === {:ok, ["A", "é", "�", "�", <<0>>, "😀"]},
      proof: ~LEAN"exact implode_chunks_law"
    )

    law(implode_reports_the_first_invalid_value(later),
      ensures:
        Value.implode_chunks([{:number, 65.0}, {:number, :nan}, later]) ===
          {:invalid, {:number, :nan}},
      proof: ~LEAN"exact implode_first_invalid_law later"
    )

    law(implode_joins_the_utf8_chunks_in_input_order(),
      ensures:
        Value.implode(
          {:array,
           [
             {:number, 65.0},
             {:number, 233.9},
             {:number, 55_296.0},
             {:number, :positive_infinity},
             {:number, -0.5},
             {:number, 128_512.0}
           ]}
        ) === {:ok, "Aé��\0😀"},
      proof: ~LEAN"exact implode_join_law"
    )

    law(binary_length_counts_bytes(text),
      requires: is_binary(text),
      ensures: Value.utf8bytelength(text) === {:ok, {:number, byte_size(text)}},
      proof: ~LEAN"exact binary_byte_count_law text requires"
    )

    law(object_presence_checks_own_fields(fields, key, order),
      requires: is_map(fields) and is_binary(key),
      ensures:
        Value.has(%Object{fields: fields, reverse_keys: order}, key) ===
          {:ok, is_map_key(fields, key)},
      proof: ~LEAN"exact ordered_object_has_law fields key order requires"
    )

    law(plain_object_presence_checks_own_fields(fields, key),
      requires: is_map(fields) and not is_map_key(fields, :__struct__) and is_binary(key),
      ensures: Value.has(fields, key) === {:ok, is_map_key(fields, key)},
      proof: ~LEAN"exact plain_object_has_law fields key requires"
    )

    law(array_presence_checks_the_truncated_index(items, index),
      requires: is_float(index) and is_integer(length(items)),
      ensures:
        Value.has({:array, items}, {:number, index}) ===
          {:ok, index > -1 and index < 2_147_483_648 and trunc(index) < length(items)},
      proof: ~LEAN"exact array_presence_law items index requires"
    )

    law(array_presence_rejects_nonfinite_indices(items),
      requires: is_integer(length(items)),
      ensures:
        Value.has({:array, items}, {:number, :nan}) === {:ok, false} and
          Value.has({:array, items}, {:number, :positive_infinity}) === {:ok, false} and
          Value.has({:array, items}, {:number, :negative_infinity}) === {:ok, false},
      proof: ~LEAN"exact nonfinite_array_presence_law items requires"
    )

    law(magnitude_of_finite_numbers(value),
      requires: is_number(value),
      ensures:
        Number.absolute(value) === abs(value) and
          Number.absolute({:number, value}) === {:number, abs(value)},
      proof: ~LEAN"exact numeric_magnitude_law value requires"
    )

    law(magnitude_of_special_numbers(),
      ensures:
        Number.absolute({:number, :negative_infinity}) === {:number, :positive_infinity} and
          Number.absolute({:number, :positive_infinity}) === {:number, :positive_infinity} and
          Number.absolute({:number, :nan}) === {:number, :nan},
      proof: ~LEAN"rfl"
    )

    law(magnitude_clears_decimal_sign(digits, exponent, value),
      requires: is_binary(digits) and is_number(value),
      ensures:
        elem(Number.absolute({:decimal, digits, exponent, true, value}), 3) === false and
          Number.absolute({:decimal, digits, exponent, false, value}) ===
            {:decimal, digits, exponent, false, value},
      proof: ~LEAN"exact decimal_magnitude_law digits exponent value requires"
    )

    law(classifies_atomic_values(),
      ensures:
        Value.type(nil) === "null" and Value.type(false) === "boolean" and
          Value.type(true) === "boolean",
      proof: ~LEAN"rfl"
    )

    law(classifies_tagged_values(payload, token, sign, digits, exponent),
      ensures:
        Value.type({:array, payload}) === "array" and Value.type({:number, payload}) === "number" and
          Value.type({:decimal, token, sign, digits, exponent}) === "number",
      proof: ~LEAN"rfl"
    )

    law(classifies_builtin_values(value),
      requires: is_number(value) or is_binary(value) or is_list(value) or is_map(value),
      ensures:
        Value.type(value) ===
          cond do
            is_number(value) -> "number"
            is_binary(value) -> "string"
            is_list(value) -> "array"
            is_map(value) -> "object"
          end,
      proof: ~LEAN"exact builtin_classification_law value requires"
    )

    law(array_length_counts_one_more(first, rest),
      requires: is_integer(length(rest)),
      ensures: Value.array_length([first | rest]) === {:ok, {:number, length(rest) + 1}},
      proof: ~LEAN"exact array_length_cons_law first rest requires"
    )
  end
end
