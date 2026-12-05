defmodule BeamJQ.Verification.S07LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @compile {:no_warn_undefined, {BeamJQ.Format, :as_text, 1}}
  laws "text conversion preserves binary identity" do
    cutoff(&BeamJQ.JSON.encode/1)

    law(binary_text_is_unchanged(),
      expects: {BeamJQ.Format.as_text(""), BeamJQ.Format.as_text("é\0")} === {"", "é\0"},
      proof: ~LEAN"""
      cbv
      """
    )
  end
end
