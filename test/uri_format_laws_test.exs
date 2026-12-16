defmodule BeamJQ.URIFormatLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Format, JSON, RuntimeError}

  laws "URI percent encoding" do
    postlude("uri_format_laws")
    cutoff(&JSON.encode/1)
    cutoff(&Format.row/2)
    cutoff(&Format.escape/2)
    cutoff(&Format.decode_base64/1)
    cutoff(&Base.encode64/1)
    cutoff(&RuntimeError.from_value/1)
    cutoff(&RuntimeError.invalid_type/2)
    cutoff(&String.Chars.to_string/1)
    termination_suffix(&Format.valid_uri_escapes?/1, ~LEAN"partial_fixpoint")

    law(uri_encoding_preserves_unreserved_bytes_and_encodes_utf8_bytewise(text),
      requires: is_binary(text),
      ensures:
        Format.run("uri", "aZ0~-_. +/é\0") === {:ok, "aZ0~-_.%20%2B%2F%C3%A9%00"} and
          case Format.run("uri", text) do
            {:ok, encoded} -> Format.valid_uri_escapes?(encoded)
          end,
      proof: ~LEAN"exact uri_example text requires"
    )

    law(uri_validation_requires_two_ascii_hexadecimal_digits_after_every_percent(suffix),
      requires: is_binary(suffix),
      ensures:
        {Format.valid_uri_escapes?("é%20%2f%FF"), Format.valid_uri_escapes?("nothing to escape"),
         Format.valid_uri_escapes?("a%20b%"), Format.valid_uri_escapes?("%0"),
         Format.valid_uri_escapes?("%Ｇf"), Format.valid_uri_escapes?("%%20" <> suffix)} ===
          {true, true, false, false, false, false},
      proof: ~LEAN"exact uri_validation_examples suffix requires"
    )

    law(uri_decoding_reads_back_encoded_utf8_and_nul(text),
      requires: is_binary(text) and String.valid?(text),
      ensures:
        Format.decode_uri("%C3%A9%2B%2F%00") === {:ok, "é+/\0"} and
          case Format.run("uri", text) do
            {:ok, encoded} -> Format.decode_uri(encoded) === {:ok, text}
          end,
      proof: ~LEAN"exact uri_round_trip_example text requires"
    )
  end
end
