defmodule BeamJQ.EvaluatorPathLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator

  @compile {:no_warn_undefined, {Evaluator, :path_intact?, 2}}
  @compile {:no_warn_undefined, {Evaluator, :prepare_navigation, 2}}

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

    law(mismatched_binding_drops_the_path(keys, expected, identifier, current),
      requires: expected !== current,
      expects:
        Evaluator.prepare_navigation(%{path: {keys, expected, {:binding, identifier}}}, current) ===
          %{path: nil},
      proof: ~LEAN"""
      unfold «mismatched_binding_drops_the_path:requires/4» at requires
      unfold «mismatched_binding_drops_the_path:ensures/4»
      let saved := Lynx.Term.tuple #[keys, expected, Lynx.Term.tuple #[.atom "binding", identifier]]
      let state := Lynx.Term.map [(.atom "path", saved)]
      have path : Lynx.Term.getMapKeys [.atom "path"] state = [saved] := rfl
      simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
      change (Elixir.BeamJQ.Evaluator.«prepare_navigation/2» state current >>= fun result =>
        Erlang.erlang.«=:=/2» result (.map [(.atom "path", .atom "nil")])) = _
      simp only [Elixir.BeamJQ.Evaluator.«prepare_navigation/2», path, saved, requires,
        Lynx.Except.guard_ok, Lynx.Except.pure_eq_ok]
      rfl
      """
    )
  end
end
