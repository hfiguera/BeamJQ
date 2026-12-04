module

public import Elixir.BeamJQ.Evaluator.Core

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core

def jqTruthy : Term → Bool
  | .atom "false" => false
  | .atom "nil" => false
  | _ => true

def truthValue (value : Bool) : Term :=
  if value then Term.true else Term.false

def truthResult (negate : Bool) (value : Term) : Term :=
  truthValue (if negate then !jqTruthy value else jqTruthy value)

def truthFilter (negate : Bool) : Term :=
  .atom (if negate then "not" else "truthy")

theorem core_truthiness (value : Term) :
    «truthy?/1» value = .ok (truthValue (jqTruthy value)) := by
  cases value <;> try rfl
  rename_i name
  by_cases nilAtom : name = "nil"
  · subst name; rfl
  · by_cases falseAtom : name = "false"
    · subst name; rfl
    · simp [«truthy?/1», jqTruthy, truthValue, nilAtom, falseAtom, Term.true]

theorem core_truth_operation (negate : Bool) (value pipeline pending context : Term) :
    «step/5» (truthFilter negate) value pipeline pending context =
      .ok (.tuple #[.atom "emit", truthResult negate value]) := by
  cases negate <;> cases result : jqTruthy value <;>
    simp [truthFilter, «step/5», core_truthiness, result, truthResult, truthValue, Term.true, Term.false,
      Erlang.erlang.«not/1»]

theorem core_selects_branch (yes no input value pipeline pending context : Term) :
    «step/5» (.tuple #[.atom "condition_result", yes, no, input]) value pipeline pending context =
      .ok (.tuple #[.atom "evaluate", (if jqTruthy value then yes else no), input, pipeline, pending]) := by
  cases result : jqTruthy value <;>
    simp [«step/5», core_truthiness, result, truthValue, Term.true, Term.false, Term.isMember]

end Elixir.BeamJQ.CoreEvaluatorLawsTest
