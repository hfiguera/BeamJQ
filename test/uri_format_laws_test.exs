defmodule BeamJQ.URIFormatLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Format, JSON, RuntimeError}

  laws "URI percent encoding" do
    postlude("uri_format_laws")
    cutoff(&JSON.encode/1)
    cutoff(&Format.row/2)
    cutoff(&Format.escape/2)
    cutoff(&Format.decode_uri/1)
    cutoff(&Format.decode_base64/1)
    cutoff(&Base.encode64/1)
    cutoff(&RuntimeError.from_value/1)
    cutoff(&RuntimeError.invalid_type/2)
    cutoff(&String.Chars.to_string/1)

    law(uri_encoding_preserves_unreserved_bytes_and_encodes_utf8_bytewise(),
      expects: Format.run("uri", "aZ0~-_. +/é\0") === {:ok, "aZ0~-_.%20%2B%2F%C3%A9%00"},
      proof: ~LEAN"exact uri_example"
    )
  end
end
