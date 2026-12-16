defmodule BeamJQ.StringPredicateLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{RuntimeError, Value}

  laws "binary string boundaries" do
    postlude("string_predicate_laws")

    # Binary arguments stay on the byte-slice branch.
    cutoff(&RuntimeError.from_value/1)
    cutoff(&Enum.any?/2)
    cutoff(&IO.warn/1)
    cutoff(&String.Chars.to_string/1)

    law(string_edges_are_byte_slices(text, part),
      requires: is_binary(text) and is_binary(part),
      ensures:
        Value.string_predicate(:startswith, text, part) ===
          {:ok,
           byte_size(part) <= byte_size(text) and part == binary_part(text, 0, byte_size(part))} and
          Value.string_predicate(:endswith, text, part) ===
            {:ok,
             byte_size(part) <= byte_size(text) and
               part == binary_part(text, byte_size(text) - byte_size(part), byte_size(part))},
      proof: ~LEAN"exact string_edges_are_byte_slices_law _ _ requires"
    )
  end
end
