defmodule BeamJQ.JSONUnicodeLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.JSON.Parser

  laws "JSON hexadecimal escapes and Unicode boundaries" do
    postlude("json_unicode_laws")
    cutoff(&Parser.fail_at/3)

    law(hexadecimal_escape_accepts_both_cases_and_rejects_other_bytes(),
      ensures:
        {Parser.hex_value("aBcD"), Parser.hex_value("0000"), Parser.hex_value("FFFF"),
         Parser.hex_value("+001"), Parser.hex_value("123"), Parser.hex_value("12345")} ===
          {{:ok, 0xABCD}, {:ok, 0}, {:ok, 0xFFFF}, :error, :error, :error},
      proof: ~LEAN"exact hex_examples"
    )

    law(surrogate_pairs_decode_the_full_supplementary_range(),
      ensures:
        {Parser.read_surrogate(0xD800, ~S"\udc00x", nil),
         Parser.read_surrogate(0xDBFF, ~S"\uDffFy", nil), Parser.read_surrogate(0xDC00, "z", nil)} ===
          {{0x10000, "x"}, {0x10FFFF, "y"}, {0xFFFD, "z"}},
      proof: ~LEAN"exact surrogate_examples"
    )

    law(bom_is_removed_only_at_the_beginning(),
      ensures:
        {Parser.strip_bom("\uFEFFnull"), Parser.strip_bom("x\uFEFF")} === {"null", "x\uFEFF"},
      proof: ~LEAN"exact bom_examples"
    )
  end
end
