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
    cutoff(&JSON.encode/1)
    termination_suffix(&Decimal.trim_coefficient_zeros/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.drop_leading_zeros/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.digit_tail/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.ascii_prefix/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.parsed_decimal/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Value.trim_left/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Value.trailing_whitespace/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Value.has_index?/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Value.implode_chunks/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Value.drop_codepoints/2, ~LEAN"partial_fixpoint")

    law(slices_complete_utf8_scalars(index),
      requires: index in [0, 1, 2, 3, 4],
      ensures:
        (
          scalar =
            case index do
              0 -> "A"
              1 -> "é"
              2 -> "\u0301"
              3 -> "🙂"
              4 -> "Z"
            end

          text = "Aé\u0301🙂Z"

          {Value.utf8_size(text), Value.utf8_slice(text, 1, 4),
           Value.utf8_slice(text, index, index), Value.utf8_slice(text, index, index + 1)} ===
            {5, "é\u0301🙂", "", scalar}
        ),
      proof: ~LEAN"""
      apply utf8_slice_example
      simp [«slices_complete_utf8_scalars:requires/1», Lynx.Term.true] at requires
      grind
      """
    )

    law(boolean_conversion_accepts_both_boolean_strings(value),
      requires: is_boolean(value),
      ensures: Value.toboolean(if(value, do: "true", else: "false")) === {:ok, value},
      proof: ~LEAN"""
      have choices : value = Lynx.Term.true ∨ value = Lynx.Term.false := by
        unfold «boolean_conversion_accepts_both_boolean_strings:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl <;> cbv
      """
    )

    law(all_trim_directions_preserve_empty_text(direction),
      requires: direction in [:left, :right, :both],
      ensures: Value.trim(direction, "") === {:ok, ""},
      proof: ~LEAN"""
      have choices : direction = .atom "left" ∨ direction = .atom "right" ∨ direction = .atom "both" := by
        simp [«all_trim_directions_preserve_empty_text:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl | rfl <;> (first | exact leading_trim_law | exact trailing_trim_law.1 | exact trailing_trim_law.2)
      """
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

    law(joining_null_and_binary_keeps_only_the_binary_text(text),
      requires: is_binary(text),
      ensures: {Value.join_value(nil), Value.join_value(text)} === {"", text},
      proof: ~LEAN"""
      cases text <;> simp [«joining_null_and_binary_keeps_only_the_binary_text:requires/1», Erlang.erlang.«is_binary/1», Lynx.Term.true, Lynx.Term.false] at requires
      rename_i bytes bits valid
      by_cases aligned : bits = 0
      case neg => simp [aligned] at requires
      subst bits
      exact Erlang.erlang.«=:=/2_self» _
      """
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

    law(explode_handles_empty_and_each_utf8_width(width),
      requires: width in [0, 1, 2, 3, 4],
      ensures:
        (
          {text, values} =
            case width do
              0 -> {"", []}
              1 -> {"A", [{:number, 65}]}
              2 -> {"é", [{:number, 233}]}
              3 -> {"€", [{:number, 8364}]}
              4 -> {"🙂", [{:number, 128_578}]}
            end

          Value.explode(text) === {:ok, {:array, values}}
        ),
      proof: ~LEAN"""
      have choices : width = .integer 0 ∨ width = .integer 1 ∨ width = .integer 2 ∨ width = .integer 3 ∨ width = .integer 4 := by
        simp [«explode_handles_empty_and_each_utf8_width:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl | rfl | rfl | rfl <;> (first | exact explode_empty_law | cbv)
      """
    )

    law(split_with_an_empty_separator_keeps_separate_unicode_scalars(count),
      requires: count in [0, 1, 2, 3, 4],
      ensures:
        (
          {text, scalars} =
            case count do
              0 -> {"", []}
              1 -> {"e", ["e"]}
              2 -> {"é", ["e", "́"]}
              3 -> {"éé", ["e", "́", "é"]}
              4 -> {"éé💡", ["e", "́", "é", "💡"]}
            end

          Value.split(text, "") === {:ok, {:array, scalars}}
        ),
      proof: ~LEAN"""
      have choices : count = .integer 0 ∨ count = .integer 1 ∨ count = .integer 2 ∨ count = .integer 3 ∨ count = .integer 4 := by
        simp [«split_with_an_empty_separator_keeps_separate_unicode_scalars:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl | rfl | rfl | rfl <;> cbv
      """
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

    law(implode_builds_ordered_utf8_chunks(sign),
      requires: sign in [:positive_infinity, :negative_infinity],
      ensures:
        Value.implode_chunks([
          {:number, 65.0},
          {:number, 233.9},
          {:number, 55_296.0},
          {:number, sign},
          {:number, -0.5},
          {:number, 128_512.0}
        ]) === {:ok, ["A", "é", "�", "�", <<0>>, "😀"]},
      proof: ~LEAN"""
      have choices : sign = .atom "positive_infinity" ∨ sign = .atom "negative_infinity" := by
        simp [«implode_builds_ordered_utf8_chunks:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl
      · exact implode_chunks_law false
      · exact implode_chunks_law true
      """
    )

    law(implode_reports_the_first_invalid_value(later),
      ensures:
        Value.implode_chunks([{:number, 65.0}, {:number, :nan}, later]) ===
          {:invalid, {:number, :nan}},
      proof: ~LEAN"exact implode_first_invalid_law later"
    )

    law(implode_joins_the_utf8_chunks_in_input_order(tagged),
      requires: is_boolean(tagged),
      ensures:
        (
          items = [
            {:number, 65.0},
            {:number, 233.9},
            {:number, 55_296.0},
            {:number, :positive_infinity},
            {:number, -0.5},
            {:number, 128_512.0}
          ]

          Value.implode(if(tagged, do: {:array, items}, else: items)) === {:ok, "Aé��\0😀"}
        ),
      proof: ~LEAN"""
      have choices : tagged = Lynx.Term.true ∨ tagged = Lynx.Term.false := by
        unfold «implode_joins_the_utf8_chunks_in_input_order:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl
      · exact implode_join_law true
      · exact implode_join_law false
      """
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

    # NumericPresence proves the conversion and index rules for arbitrary
    # numeric selectors. These fractions exercise both sides of zero.
    law(array_presence_uses_decimal_conversion(items),
      requires: is_integer(length(items)),
      ensures:
        (
          {:ok, key} = Decimal.parse("0.5")

          {Value.has(items, key), Value.has({:array, items}, -0.5)} ===
            {{:ok, items !== []}, {:ok, items !== []}}
        ),
      proof: ~LEAN"exact decimal_presence_law items requires"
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

    law(magnitude_of_special_numbers(special),
      requires: special in [:nan, :negative_infinity, :positive_infinity],
      ensures:
        Number.absolute({:number, special}) ===
          {:number, if(special == :nan, do: :nan, else: :positive_infinity)},
      proof: ~LEAN"""
      have choices : special = .atom "nan" ∨ special = .atom "negative_infinity" ∨ special = .atom "positive_infinity" := by
        simp [«magnitude_of_special_numbers:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl | rfl <;> rfl
      """
    )

    law(magnitude_clears_decimal_sign(digits, exponent, value),
      requires: is_binary(digits) and is_number(value),
      ensures:
        elem(Number.absolute({:decimal, digits, exponent, true, value}), 3) === false and
          Number.absolute({:decimal, digits, exponent, false, value}) ===
            {:decimal, digits, exponent, false, value},
      proof: ~LEAN"exact decimal_magnitude_law digits exponent value requires"
    )

    law(classifies_atomic_values(value),
      requires: value in [nil, true, false],
      ensures: Value.type(value) === if(is_nil(value), do: "null", else: "boolean"),
      proof: ~LEAN"""
      have choices : value = .atom "nil" ∨ value = .atom "true" ∨ value = .atom "false" := by
        simp [«classifies_atomic_values:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl | rfl <;> cbv
      """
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
