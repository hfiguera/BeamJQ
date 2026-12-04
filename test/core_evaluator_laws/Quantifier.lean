module

public import Elixir.BeamJQ.CoreEvaluatorLawsTest
public import Truth

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core
open Erlang.erlang

def quantifierEmit (decisive : Bool) : Term := .tuple #[.atom "emit", truthValue decisive]

theorem quantifier_matches (value : Term) (decisive : Bool) :
    «quantifier_result/2» value (truthValue decisive) =
      .ok (if jqTruthy value == decisive then quantifierEmit decisive else .atom "advance") := by
  cases decisive <;> cases result : jqTruthy value <;>
    simp [«quantifier_result/2», core_truthiness, quantifierEmit, truthValue, result, «==/2», Term.true, Term.false]

theorem accepts_decisive_predicate_result_law (value : Term) :
    «accepts_decisive_predicate_result:ensures/1» value = .ok Term.true := by
  unfold «accepts_decisive_predicate_result:ensures/1»
  rw [core_truthiness, Lynx.Except.ok_bind]
  have acceptTrue := quantifier_matches value true
  have acceptFalse := quantifier_matches value false
  cases result : jqTruthy value <;>
    simp [truthValue, quantifierEmit, result, Term.true, Term.false] at acceptTrue acceptFalse <;>
    simp [truthValue, Term.true, Term.false, acceptTrue, acceptFalse, Lynx.Except.andAlso, «=:=/2»]

theorem quantifier_default (decisive : Bool) :
    «quantifier_default/1» (truthValue decisive) = .ok (.tuple #[.atom "literal", truthValue (!decisive)]) := by
  cases decisive <;> rfl

inductive QuantifierEvent where
  | output (value : Term)
  | error (reason : Term)

inductive QuantifierDecision where
  | answer (value : Term)
  | failed (reason : Term)

def isDecisive (decisive : Bool) : QuantifierEvent → Bool
  | .output value => jqTruthy value == decisive
  | .error _ => true

def quantifierObservation (decisive : Bool) (events : List QuantifierEvent) :
    QuantifierDecision × List QuantifierEvent :=
  match events.dropWhile (!isDecisive decisive ·) with
  | [] => (.answer (truthValue (!decisive)), [])
  | .output _ :: rest => (.answer (truthValue decisive), rest)
  | .error reason :: rest => (.failed reason, rest)

def runQuantifier (decisive : Bool) : List QuantifierEvent →
    Except Lynx.Exception (QuantifierDecision × List QuantifierEvent)
  | [] => do
    match ← «quantifier_default/1» (truthValue decisive) with
    | .tuple ⟨[.atom "literal", result]⟩ => pure (.answer result, [])
    | unexpected => .error (.error unexpected)
  | .error reason :: rest => .ok (.failed reason, rest)
  | .output value :: rest => do
    match ← «quantifier_result/2» value (truthValue decisive) with
    | .atom "advance" => runQuantifier decisive rest
    | .tuple ⟨[.atom "emit", result]⟩ => pure (.answer result, rest)
    | unexpected => .error (.error unexpected)

theorem quantifier_stops_at_first_decision (decisive : Bool) (events : List QuantifierEvent) :
    runQuantifier decisive events = .ok (quantifierObservation decisive events) := by
  induction events with
  | nil => simp [runQuantifier, quantifier_default, quantifierObservation]
  | cons event rest ih =>
    cases event with
    | error reason => rfl
    | output value =>
      cases decision : (jqTruthy value == decisive) <;>
        simp [runQuantifier, quantifier_matches, quantifierEmit, quantifierObservation, isDecisive, decision, ih]

end Elixir.BeamJQ.CoreEvaluatorLawsTest
