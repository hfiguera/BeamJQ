defmodule BeamJQ.EvaluatorPathLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Navigation

  laws "evaluator path result validation" do
    postlude("evaluator_path_laws")

    law(untracked_results_pass_path_validation(result),
      ensures: Navigation.path_intact?(nil, result),
      proof: ~LEAN"rfl"
    )

    law(tracked_results_use_exact_value_equality(keys, expected, mode, result),
      ensures: Navigation.path_intact?({keys, expected, mode}, result) === (expected === result),
      proof: ~LEAN"""
      simp [«tracked_results_use_exact_value_equality:ensures/4»,
        Elixir.BeamJQ.Evaluator.Navigation.«path_intact?/2», Erlang.erlang.«=:=/2»]
      """
    )

    law(mismatched_binding_drops_the_path(keys, expected, identifier, current),
      requires: expected !== current,
      ensures:
        Navigation.prepare_navigation(%{path: {keys, expected, {:binding, identifier}}}, current) ===
          %{path: nil},
      proof:
        ~LEAN"exact mismatched_binding_drops_the_path_law keys expected identifier current requires"
    )

    law(flatten_runs_with_untracked_navigation(current),
      ensures: Navigation.flatten_action(%{path: nil}, current) === {:run, %{path: nil}},
      proof: ~LEAN"exact flatten_runs_with_untracked_navigation_law current"
    )

    law(flatten_keeps_a_matching_path(keys, current, mode),
      ensures:
        Navigation.flatten_action(%{path: {keys, current, mode}}, current) ===
          {:run, %{path: {keys, current, mode}}},
      proof: ~LEAN"exact flatten_keeps_a_matching_path_law keys current mode"
    )

    law(flatten_runs_after_clearing_a_stale_binding(keys, expected, identifier, current),
      requires: expected !== current,
      ensures:
        Navigation.flatten_action(%{path: {keys, expected, {:binding, identifier}}}, current) ===
          {:run, %{path: nil}},
      proof:
        ~LEAN"exact flatten_runs_after_clearing_a_stale_binding_law keys expected identifier current requires"
    )

    law(flatten_rejects_a_mismatched_strict_path(keys, expected, identifier, current),
      requires: expected !== current,
      ensures:
        Navigation.flatten_action(%{path: {keys, expected, {:strict, identifier}}}, current) ===
          {:invalid_path, %{path: {keys, expected, {:strict, identifier}}}},
      proof:
        ~LEAN"exact flatten_rejects_a_mismatched_strict_path_law keys expected identifier current requires"
    )
  end
end
