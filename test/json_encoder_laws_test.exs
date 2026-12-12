defmodule BeamJQ.JSONEncoderLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Decimal, JSON, Number, Object}

  @compile {:no_warn_undefined, {JSON, :encode, 2}}

  laws "JSON encoder depth guard" do
    postlude("json_encoder_laws")
    cutoff(&JSON.encode_items/2)
    cutoff(&JSON.encode_fields/2)
    cutoff(&Object.entries/1)
    cutoff(&Number.display/1)
    cutoff(&Decimal.display/1)
    cutoff(&Decimal.from_float/1)
    cutoff(&Elixir.JSON.encode!/1)
    cutoff(&JSON.encode_string/1)

    law(depth_guard_handles_every_value_beyond_the_limit(value, depth),
      requires: is_integer(depth) and depth > 10_000,
      expects: JSON.encode(value, depth) === "<skipped: too deep>",
      proof: ~LEAN"exact encoder_depth_guard_law value depth requires"
    )
  end
end
