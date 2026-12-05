defmodule BeamJQ.Verification.S12LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @compile {:no_warn_undefined, {BeamJQ.RegexEngine, :compile_option, 1}}
  laws "regex compiler flag mapping" do
    law(verified_s12(),
      expects:
        {BeamJQ.RegexEngine.compile_option(?i), BeamJQ.RegexEngine.compile_option(?x),
         BeamJQ.RegexEngine.compile_option(?m), BeamJQ.RegexEngine.compile_option(?p),
         BeamJQ.RegexEngine.compile_option(?g)} ===
          {[:caseless], [:extended], [:dotall], [:dotall], []},
      proof: ~LEAN"""
      cbv
      """
    )
  end
end
