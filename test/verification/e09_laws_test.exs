defmodule BeamJQ.Verification.E09LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @compile {:no_warn_undefined, {BeamJQ.Evaluator, :halt_status, 1}}
  laws "halt status normalization" do
    law(status_truncates_and_saturates(),
      expects:
        {BeamJQ.Evaluator.halt_status(-0.75), BeamJQ.Evaluator.halt_status(17.75),
         BeamJQ.Evaluator.halt_status(2_147_483_648.0), BeamJQ.Evaluator.halt_status(:nan)} ===
          {0, 17, -2_147_483_648, -2_147_483_648},
      proof: ~LEAN"""
      cbv
      """
    )
  end
end
