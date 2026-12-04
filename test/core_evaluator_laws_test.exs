defmodule BeamJQ.CoreEvaluatorLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Core

  laws "core evaluator transitions" do
    postlude("core_evaluator_laws")

    law(schedules_pipe(left, right, value, pipeline, pending, context),
      expects:
        Core.step({:pipe, left, right}, value, pipeline, pending, context) ===
          {:evaluate, left, value, [right | pipeline], pending},
      proof: ~LEAN"""
      exact schedules_pipe_law _ _ _ _ _ _
      """
    )
  end
end
