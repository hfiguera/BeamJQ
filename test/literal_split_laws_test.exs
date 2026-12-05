defmodule BeamJQ.LiteralSplitLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{RuntimeError, Value}

  laws "literal split with one-byte separators" do
    postlude("literal_split_laws")
    cutoff(&RuntimeError.from_value/1)
    cutoff(&String.codepoints/1)

    law(literal_split_keeps_empty_fields(),
      expects:
        {Value.split(":é::", ":"), Value.split("", ":")} ===
          {{:ok, {:array, ["", "é", "", ""]}}, {:ok, {:array, []}}},
      proof: ~LEAN"exact literal_split_law"
    )
  end
end
