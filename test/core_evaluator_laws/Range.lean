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

inductive RangeVisits (step : Term → Term) (finished : Term → Bool)
    (bound mode pipeline pending context : Term) : Term → List Term → Prop
  | done {current : Term}
      (advances : «range_action/7» (rangeDecision (finished current)) current bound mode pipeline pending context =
        .ok (.atom "advance")) :
      RangeVisits step finished bound mode pipeline pending context current []
  | more {current : Term} {rest : List Term}
      (emits : «range_action/7» (rangeDecision (finished current)) current bound mode pipeline pending context =
        .ok (.tuple #[.atom "emit", current, .cons (rangeResume current bound mode pipeline context) pending]))
      (remaining : RangeVisits step finished bound mode pipeline pending context (step current) rest) :
      RangeVisits step finished bound mode pipeline pending context current (current :: rest)

theorem range_emits_until_bound (step : Term → Term) (finished : Term → Bool)
    (bound mode pipeline pending context current : Term) (count : Nat)
    (ends : finished (rangeSuccessors step current count) = true)
    (continues : ∀ i < count, finished (rangeSuccessors step current i) = false) :
    RangeVisits step finished bound mode pipeline pending context current (rangePrefix step count current) := by
  induction count generalizing current with
  | zero =>
    apply RangeVisits.done
    change finished current = true at ends
    rw [ends]
    rfl
  | succ count ih =>
    apply RangeVisits.more
    · rw [show finished current = false from continues 0 (by omega)]
      rfl
    · apply ih
      · rwa [range_step_commutes]
      · intro i before
        rw [range_step_commutes]
        exact continues (i + 1) (by omega)

end Elixir.BeamJQ.CoreEvaluatorLawsTest
