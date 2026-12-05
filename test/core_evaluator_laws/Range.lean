module

public import Elixir.BeamJQ.CoreEvaluatorLawsTest

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core
open Erlang.erlang

theorem range_resumes_law (current bound mode pipeline pending context : Term) :
    «range_resumes_only_when_unfinished:ensures/6» current bound mode pipeline pending context =
      .ok Term.true := by
  simp [«range_resumes_only_when_unfinished:ensures/6», «range_action/7», «=:=/2»]

def rangeResume (current bound mode pipeline context : Term) : Term :=
  .tuple #[.atom "range_next", .tuple #[current, bound, mode], pipeline, context]

def rangeSuccessors (step : Term → Term) (start : Term) : Nat → Term
  | 0 => start
  | n + 1 => step (rangeSuccessors step start n)

def rangePrefix (step : Term → Term) : Nat → Term → List Term
  | 0, _ => []
  | n + 1, current => current :: rangePrefix step n (step current)

theorem range_step_commutes (step : Term → Term) (start : Term) (n : Nat) :
    rangeSuccessors step (step start) n = rangeSuccessors step start (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rangeSuccessors, ih]

def rangeDecision (finished : Bool) : Term := if finished then Term.true else Term.false

inductive RangeVisits (step : Term → Term) (decision : Term → Except Lynx.Exception Term)
    (bound mode pipeline pending context : Term) : Term → List Term → Prop
  | done {current : Term}
      (advances : (decision current >>= fun result =>
        «range_action/7» result current bound mode pipeline pending context) = .ok (.atom "advance")) :
      RangeVisits step decision bound mode pipeline pending context current []
  | more {current : Term} {rest : List Term}
      (emits : (decision current >>= fun result =>
        «range_action/7» result current bound mode pipeline pending context) =
          .ok (.tuple #[.atom "emit", current, .cons (rangeResume current bound mode pipeline context) pending]))
      (remaining : RangeVisits step decision bound mode pipeline pending context (step current) rest) :
      RangeVisits step decision bound mode pipeline pending context current (current :: rest)

theorem range_emits_until_bound (step : Term → Term) (decision : Term → Except Lynx.Exception Term)
    (bound mode pipeline pending context current : Term) (count : Nat)
    (ends : decision (rangeSuccessors step current count) = .ok Term.true)
    (continues : ∀ i < count, decision (rangeSuccessors step current i) = .ok Term.false) :
    RangeVisits step decision bound mode pipeline pending context current (rangePrefix step count current) := by
  induction count generalizing current with
  | zero =>
    apply RangeVisits.done
    change decision current = .ok Term.true at ends
    rw [ends]
    rfl
  | succ count ih =>
    apply RangeVisits.more
    · rw [show decision current = .ok Term.false from continues 0 (by omega)]
      rfl
    · apply ih
      · rwa [range_step_commutes]
      · intro i before
        rw [range_step_commutes]
        exact continues (i + 1) (by omega)

end Elixir.BeamJQ.CoreEvaluatorLawsTest
