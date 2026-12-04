module

public import Elixir.BeamJQ.CoreEvaluatorLawsTest
public import Elixir.BeamJQ.Evaluator.Core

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

end Elixir.BeamJQ.CoreEvaluatorLawsTest
