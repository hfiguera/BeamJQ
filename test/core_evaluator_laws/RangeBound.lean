module

public import Range
public import Elixir.BeamJQ.Number

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core
open Elixir.BeamJQ.Number
open Erlang.erlang

inductive RangeNumber where
  | finite (value : Term.FiniteFloat)
  | negativeInfinity
  | positiveInfinity
  | nan

def RangeNumber.double : RangeNumber → Term
  | .finite value => .float value
  | .negativeInfinity => .atom "negative_infinity"
  | .positiveInfinity => .atom "positive_infinity"
  | .nan => .atom "nan"

def RangeNumber.encode (value : RangeNumber) : Term := .tuple #[.atom "number", value.double]

def unitBoundReached : RangeNumber → RangeNumber → Bool
  | .nan, _ | _, .nan => false
  | _, .negativeInfinity | .positiveInfinity, _ => true
  | .negativeInfinity, _ | _, .positiveInfinity => false
  | .finite current, .finite bound => compareOfLessAndEq current.toRat bound.toRat != .lt

theorem unit_bound_matches (current bound : RangeNumber) :
    «double_gte?/2» current.encode bound.encode = .ok (rangeDecision (unitBoundReached current bound)) := by
  unfold «double_gte?/2»
  cases current <;> cases bound <;>
    simp [RangeNumber.encode, RangeNumber.double, «double/1», «/=/2», Term.true, Term.false,
      unitBoundReached, rangeDecision]
  all_goals unfold «order/2»
  all_goals try rfl
  rename_i current bound
  by_cases less : current.toRat < bound.toRat <;> by_cases equal : current.toRat = bound.toRat <;>
    simp [«==/2», «</2», Term.compare_floats, compareOfLessAndEq, less, equal, Term.true, Term.false]

theorem unit_range_emits_until_bound (step : Term → Term) (bound : RangeNumber)
    (pipeline pending context start : Term) (count : Nat)
    (ends : ∃ current : RangeNumber, rangeSuccessors step start count = current.encode ∧
      unitBoundReached current bound = true)
    (continues : ∀ i < count, ∃ current : RangeNumber, rangeSuccessors step start i = current.encode ∧
      unitBoundReached current bound = false) :
    RangeVisits step (fun current => «double_gte?/2» current bound.encode)
      bound.encode (.atom "unit") pipeline pending context start (rangePrefix step count start) := by
  apply range_emits_until_bound
  · obtain ⟨current, encoded, reached⟩ := ends
    change «double_gte?/2» (rangeSuccessors step start count) bound.encode = .ok Term.true
    rw [encoded, unit_bound_matches, reached]
    rfl
  · intro i before
    obtain ⟨current, encoded, reached⟩ := continues i before
    change «double_gte?/2» (rangeSuccessors step start i) bound.encode = .ok Term.false
    rw [encoded, unit_bound_matches, reached]
    rfl

theorem finite_range_bound_law (left right : Term)
    (requires : «unit_range_uses_ieee_order:requires/2» left right = .ok Term.true) :
    «unit_range_uses_ieee_order:ensures/2» left right = .ok Term.true := by
  simp only [«unit_range_uses_ieee_order:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨leftFloat, rightFloat⟩ := requires
  cases left <;> simp [«is_float/1», Term.true, Term.false] at leftFloat
  cases right <;> simp [«is_float/1», Term.true, Term.false] at rightFloat
  rename_i a b
  unfold «unit_range_uses_ieee_order:ensures/2»
  change («double_gte?/2» (RangeNumber.finite a).encode (RangeNumber.finite b).encode >>= _) = _
  rw [unit_bound_matches, Lynx.Except.ok_bind]
  cases result : compareOfLessAndEq a.toRat b.toRat <;>
    simp [unitBoundReached, rangeDecision, «>=/2», Term.compare_floats, result, Term.true, Term.false, «=:=/2»]

theorem nan_range_bound_law (pipeline pending context : Term) :
    «nan_bound_schedules_unit_successor:ensures/3» pipeline pending context = .ok Term.true := by
  unfold «nan_bound_schedules_unit_successor:ensures/3»
  change («double_gte?/2» (RangeNumber.finite ⟨false, 1024, 0⟩).encode RangeNumber.nan.encode >>= _) = _
  rw [unit_bound_matches]
  simp [unitBoundReached, rangeDecision, «range_action/7», «=:=/2»]

end Elixir.BeamJQ.CoreEvaluatorLawsTest
