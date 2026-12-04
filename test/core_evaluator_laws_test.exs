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

    law(logical_negation(value, pipeline, pending, context),
      expects:
        Core.step(:not, value, pipeline, pending, context) === {:emit, value in [false, nil]},
      proof: ~LEAN"""
      exact logical_negation_law _ _ _ _
      """
    )

    law(lowers_booleans(left, right),
      expects:
        BeamJQ.Compiler.infix_filter(:and, left, right) ===
          {:conditional, left, {:pipe, right, :truthy}, {:literal, false}} and
          BeamJQ.Compiler.infix_filter(:or, left, right) ===
            {:conditional, left, {:literal, true}, {:pipe, right, :truthy}},
      proof: ~LEAN"""
      exact lowers_booleans_law _ _
      """
    )

    law(schedules_inputs(value, pipeline, pending, context),
      expects:
        Core.step(:inputs, value, pipeline, pending, context) ===
          {:read_inputs, [{:inputs, value, pipeline, context} | pending]},
      proof: ~LEAN"""
      exact schedules_inputs_law _ _ _ _
      """
    )
  end
end
