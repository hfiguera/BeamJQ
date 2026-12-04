module

public import Elixir.BeamJQ.CoreEvaluatorLawsTest
public import Truth

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core

theorem schedules_pipe_law (left right value pipeline pending context : Term) :
    «schedules_pipe:ensures/6» left right value pipeline pending context = .ok Term.true := by
  unfold «schedules_pipe:ensures/6» «step/5»
  simp [Erlang.erlang.«=:=/2»]

theorem schedules_inputs_law (value pipeline pending context : Term) :
    «schedules_inputs:ensures/4» value pipeline pending context = .ok Term.true := by
  unfold «schedules_inputs:ensures/4» «step/5»
  simp [Erlang.erlang.«=:=/2»]

theorem logical_negation_law (value pipeline pending context : Term) :
    «logical_negation:ensures/4» value pipeline pending context = .ok Term.true := by
  unfold «logical_negation:ensures/4»
  change («step/5» (truthFilter true) value pipeline pending context >>= _) = _
  rw [core_truth_operation, Lynx.Except.ok_bind]
  cases value <;> simp [jqTruthy, truthResult, truthValue, Erlang.erlang.«=:=/2»]
  rename_i atom
  by_cases f : atom = "false" <;> by_cases n : atom = "nil" <;>
    simp_all

end Elixir.BeamJQ.CoreEvaluatorLawsTest
