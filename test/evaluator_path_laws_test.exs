defmodule BeamJQ.EvaluatorPathLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator

  @compile {:no_warn_undefined, {Evaluator, :path_intact?, 2}}

  laws "evaluator path result validation" do
    law(untracked_results_pass_path_validation(result),
      expects: Evaluator.path_intact?(nil, result),
      proof: ~LEAN"rfl"
    )

    law(tracked_results_use_exact_value_equality(keys, expected, mode, result),
      expects: Evaluator.path_intact?({keys, expected, mode}, result) === (expected === result),
      proof: ~LEAN"""
      simp [«tracked_results_use_exact_value_equality:ensures/4»,
        Elixir.BeamJQ.Evaluator.«path_intact?/2», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
