defmodule BeamJQ.JSONUnicodeLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.JSON.Parser

  laws "JSON hexadecimal escapes and Unicode boundaries" do
    postlude("json_unicode_laws")
    cutoff(&Parser.fail_at/3)

    law(hexadecimal_escape_accepts_both_cases_and_rejects_other_bytes(upper),
      requires: is_boolean(upper),
      ensures:
        {Parser.hex_value(if(upper, do: "ABCD", else: "aBcD")), Parser.hex_value("0000"),
         Parser.hex_value(if(upper, do: "FFFF", else: "ffff")), Parser.hex_value("+001"),
         Parser.hex_value("123"), Parser.hex_value("12345")} ===
          {{:ok, 0xABCD}, {:ok, 0}, {:ok, 0xFFFF}, :error, :error, :error},
      proof: ~LEAN"""
      have choices : upper = Lynx.Term.true ∨ upper = Lynx.Term.false := by
        unfold «hexadecimal_escape_accepts_both_cases_and_rejects_other_bytes:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      exact hex_examples upper choices
      """
    )

    law(surrogate_pairs_decode_the_full_supplementary_range(state),
      ensures:
        {Parser.read_surrogate(0xD800, ~S"\udc00x", state),
         Parser.read_surrogate(0xDBFF, ~S"\uDffFy", state),
         Parser.read_surrogate(0xDC00, "z", state)} ===
          {{0x10000, "x"}, {0x10FFFF, "y"}, {0xFFFD, "z"}},
      proof: ~LEAN"exact surrogate_examples state"
    )

    law(bom_is_removed_only_at_the_beginning(payload),
      requires: is_binary(payload),
      ensures:
        {Parser.strip_bom("\uFEFF" <> payload), Parser.strip_bom("x\uFEFF")} ===
          {payload, "x\uFEFF"},
      proof: ~LEAN"exact bom_examples payload requires"
    )
  end
end
