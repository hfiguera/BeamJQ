defmodule BeamJQ.Verification.S12LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "regex compiler flag mapping" do
    law(compiler_flags_map_to_regex_options(),
      ensures:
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
