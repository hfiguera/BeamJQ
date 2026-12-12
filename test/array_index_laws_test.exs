defmodule BeamJQ.ArrayIndexLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.ArrayIndex

  @compile {:no_warn_undefined, {ArrayIndex, :address, 1}}

  laws "sparse array indexing" do
    postlude("array_index_laws")

    law(block_address_recovers_position(position),
      requires: is_integer(position) and position >= 0,
      expects:
        case ArrayIndex.address(position) do
          {block, offset} -> block * 32 + offset === position and offset >= 0 and offset < 32
        end,
      proof: ~LEAN"exact address_law position requires"
    )
  end
end
