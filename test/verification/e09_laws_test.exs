defmodule BeamJQ.Verification.E09LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "halt status normalization" do
    law(status_truncates_and_saturates(),
      ensures:
        {BeamJQ.Evaluator.halt_status(-0.75), BeamJQ.Evaluator.halt_status(17.75),
         BeamJQ.Evaluator.halt_status(2_147_483_648.0), BeamJQ.Evaluator.halt_status(:nan)} ===
          {0, 17, -2_147_483_648, -2_147_483_648},
      proof: ~LEAN"""
      cbv
      """
    )
  end
end
