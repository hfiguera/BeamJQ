defmodule BeamJQ.Verification.S12LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @compile {:no_warn_undefined, {BeamJQ.RegexEngine, :compile_option, 1}}
  laws "regex compiler flag mapping" do
    law(compiler_flags_map_to_regex_options(),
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
