defmodule BeamJQ.Verification.N05LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{ArrayDeletion, Decimal, Number, Path, RuntimeError, Value}

  laws "default and invalid slice bounds" do
    cutoff(&BeamJQ.Number.double/1)

    law(omitted_and_invalid_slice_bounds(size, default),
      ensures:
        {BeamJQ.Path.slice_bound(nil, size, default),
         BeamJQ.Path.slice_bound(false, size, default),
         BeamJQ.Path.slice_bound("bad", size, default)} === {{:ok, default}, :invalid, :invalid},
      proof: ~LEAN"""
      simp [«omitted_and_invalid_slice_bounds:ensures/2», Elixir.BeamJQ.Path.«slice_bound/3», Erlang.erlang.«=:=/2», Lynx.Except.andAlso, Lynx.Except.orElse, Erlang.erlang.«is_number/1», Erlang.erlang.«is_tuple/1»]
      """
    )
  end

  laws "slice bound normalization and UTF-8 spans" do
    postlude("../slice_bound_laws")
    cutoff(&String.to_charlist/1)
    cutoff(&Path.array_indexes/4)
    cutoff(&Enum.slice/3)
    cutoff(&RuntimeError.invalid_index/2)
    termination_suffix(&Value.drop_codepoints/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Path.access/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Path.array_at_position/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.trim_coefficient_zeros/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.drop_leading_zeros/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.digit_tail/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.ascii_prefix/2, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.parsed_decimal/1, ~LEAN"partial_fixpoint")

    law(integral_endpoints_define_a_bounded_span(first, last, size),
      requires: is_integer(first) and is_integer(last) and is_integer(size) and size >= 0,
      ensures:
        case ArrayDeletion.slice_span(
               ArrayDeletion.clip_bound(first, size),
               ArrayDeletion.clip_bound(last, size)
             ) do
          {start, stop} -> start >= 0 and stop >= start and size >= stop
        end,
      proof: ~LEAN"exact integral_span_law first last size requires"
    )

    law(ieee_endpoints_use_the_actual_container_size_or_default(size, default),
      ensures:
        {Path.slice_bound({:number, :nan}, size, default),
         Path.slice_bound({:number, :negative_infinity}, size, default),
         Path.slice_bound({:number, :positive_infinity}, size, default)} ===
          {{:ok, default}, {:ok, 0}, {:ok, size}},
      proof: ~LEAN"exact special_endpoint_law size default"
    )

    law(finite_endpoints_normalize_to_a_bounded_span(first, last, size),
      requires:
        is_float(first) and is_float(last) and is_integer(size) and size >= 0 and
          is_float(ArrayDeletion.position(first, size)) and
          is_float(ArrayDeletion.position(last, size)),
      ensures:
        case Path.slice_range(size, Path.slice_key({:number, first}, {:number, last})) do
          {:ok, start, stop} -> start >= 0 and stop >= start and size >= stop
        end,
      proof: ~LEAN"exact finite_span_law first last size requires"
    )

    law(default_and_special_endpoints_form_a_complete_or_empty_span(size),
      requires: is_integer(size) and size >= 0,
      ensures:
        {Path.slice_range(size, Path.slice_key(nil, {:number, :nan})),
         Path.slice_range(size, Path.slice_key({:number, :negative_infinity}, nil)),
         Path.slice_range(
           size,
           Path.slice_key({:number, :positive_infinity}, {:number, :negative_infinity})
         )} === {{:ok, 0, size}, {:ok, 0, size}, {:ok, size, size}},
      proof: ~LEAN"exact special_span_law size requires"
    )

    law(access_uses_clipped_and_default_bounds_on_utf8_strings(empty),
      requires: is_boolean(empty),
      ensures:
        (
          text = if empty, do: "", else: "Aé\u0301🙂Z"

          {Path.access(text, Path.slice_key(nil, {:number, :positive_infinity})),
           Path.access(text, Path.slice_key({:number, :positive_infinity}, nil))} ===
            {{:ok, text}, {:ok, ""}}
        ),
      proof: ~LEAN"""
      have choices : empty = Lynx.Term.true ∨ empty = Lynx.Term.false := by
        unfold «access_uses_clipped_and_default_bounds_on_utf8_strings:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl <;> (set_option maxRecDepth 4096 in cbv)
      """
    )

    law(access_rounds_fractional_bounds_at_utf8_scalar_boundaries(fractional),
      requires: is_boolean(fractional),
      ensures:
        (
          {start, stop} = if fractional, do: {1.5, 3.5}, else: {1.0, 4.0}

          Path.access("Aé\u0301🙂Z", Path.slice_key({:number, start}, {:number, stop})) ===
            {:ok, "é\u0301🙂"}
        ),
      proof: ~LEAN"""
      have choices : fractional = Lynx.Term.true ∨ fractional = Lynx.Term.false := by
        unfold «access_rounds_fractional_bounds_at_utf8_scalar_boundaries:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl <;> (set_option maxRecDepth 4096 in cbv)
      """
    )

    law(parsed_half_slices_the_first_utf8_scalar(ascii),
      requires: is_boolean(ascii),
      ensures:
        case Decimal.parse("0.5") do
          {:ok, bound} ->
            text = if ascii, do: "A🙂é", else: "é🙂A"

            Path.access(text, Path.slice_key(bound, bound)) ===
              {:ok, if(ascii, do: "A", else: "é")}
        end,
      proof: ~LEAN"""
      have choices : ascii = Lynx.Term.true ∨ ascii = Lynx.Term.false := by
        unfold «parsed_half_slices_the_first_utf8_scalar:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl
      · exact half_source_selects_the_first_scalar true
      · exact half_source_selects_the_first_scalar false
      """
    )

    law(decimal_endpoints_use_their_cached_binary64_value(size),
      requires: is_integer(size) and size >= 0,
      ensures:
        Path.slice_range(
          size,
          Path.slice_key(
            {:decimal, "1", -1000, true, -0.0},
            {:decimal, :infinity, 0, false, :positive_infinity}
          )
        ) === {:ok, 0, size},
      proof: ~LEAN"exact cached_decimal_span_law size requires"
    )

    law(long_decimal_overflow_clips_to_both_container_edges(size, cache),
      requires: is_integer(size) and size >= 0,
      ensures:
        Path.slice_range(
          size,
          Path.slice_key(
            {:decimal, "123456789123456789", 1000, true, cache},
            {:decimal, "123456789123456789", 1000, false, cache}
          )
        ) === {:ok, 0, size},
      proof: ~LEAN"exact long_decimal_overflow_span_law size cache requires"
    )
  end
end
