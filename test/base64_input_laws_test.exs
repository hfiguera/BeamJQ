defmodule BeamJQ.Base64InputLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Format

  @compile {:no_warn_undefined, {Format, :base64_input, 1}}

  laws "Base64 decoder input" do
    postlude("base64_input_laws")
    termination_suffix(&Format.valid_base64_digits?/1, ~LEAN"partial_fixpoint")

    law(base64_validation_uses_the_prefix_and_prioritizes_invalid_digits(),
      expects:
        {Format.base64_input("Zm9v==ignored"), Format.base64_input("="),
         Format.base64_input("Z="), Format.base64_input("?=")} ===
          {{:ok, "Zm9v"}, {:ok, ""}, {:error, "trailing base64 byte found"},
           {:error, "is not valid base64 data"}},
      proof: ~LEAN"exact base64_input_examples"
    )
  end
end
