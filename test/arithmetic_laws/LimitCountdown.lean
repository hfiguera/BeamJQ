module

public import Countdown
public import Elixir.BeamJQ.Evaluator.Limit

@[expose] public section

namespace Elixir.BeamJQ.ArithmeticLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Limit
open Erlang.erlang
open Erlang.lists

def liveLimit (id count later : Term) : Term :=
  .cons (.tuple #[id, .tuple #[.atom "limit_remaining", count]]) later

def roundedOrder (remaining : Term.FiniteFloat) : Term :=
  .atom (if remaining.toRat < 0 then "lt" else if remaining.toRat = 0 then "eq" else "gt")

private theorem compare_zero_cases (value : Rat) : value < 0 ∨ value = 0 ∨ 0 < value := by
  by_cases below : value < 0
  · exact Or.inl below
  · by_cases equal : value = 0
    · exact Or.inr (Or.inl equal)
    · exact Or.inr (Or.inr (Rat.lt_of_le_of_ne (Rat.not_lt.mp below) (Ne.symm equal)))

theorem limit_uses_rounded_countdown (depth : Nat) (count remaining : Term.FiniteFloat)
    (rounded : FiniteOperation.subtract.round count oneDepth = some remaining) (pending id : Term) :
    «consume/3» (flattenDispatch depth) pending id (number (.float count)) =
      (fun queue => Term.tuple #[.atom "ok", queue]) <$>
        «update_pending/4» pending id (number (.float remaining)) (roundedOrder remaining) := by
  have subtraction := subtract_depth depth (.wrapped count)
  change Elixir.BeamJQ.Operators.«binary/3» (flattenDispatch depth) (.atom "subtract")
    (number (.float count)) (.integer 1) = _ at subtraction
  unfold decreaseByOne NumericDepth.float at subtraction
  rw [rounded] at subtraction
  change _ = Except.ok (numericResult (.float remaining)) at subtraction
  unfold «consume/3»
  rw [subtraction, Lynx.Except.ok_bind]
  change (Elixir.BeamJQ.Comparison.«compare/2» (number (.float remaining)) (.integer 0) >>= _) = _
  rw [compare_wrapped_to_zero, Lynx.Except.ok_bind]
  rfl

private theorem head_continues (id count remaining later : Term) :
    «update_pending/4» (liveLimit id count later) id remaining (.atom "gt") =
      .ok (liveLimit id remaining later) := by
  unfold «update_pending/4» Elixir.List.«keyreplace/4» «keyreplace/4» «keyreplace3/4»
  simp [liveLimit, «+/2_integers», «>/2_integers», «and/2», «element/2», «==/2», Term.true]

private theorem head_exhausted (id count remaining later order : Term)
    (exhausted : order = .atom "lt" ∨ order = .atom "eq") :
    «update_pending/4» (liveLimit id count later) id remaining order = .ok later := by
  have reaches : «boundary/2» (liveLimit id count later) id = .ok (liveLimit id count later) := by
    unfold «boundary/2» liveLimit
    simp [«=:=/2», Term.true]
  rcases exhausted with rfl | rfl <;>
    unfold «update_pending/4» <;>
    rw [reaches, Lynx.Except.ok_bind] <;>
    simp [liveLimit, «=:=/2», Term.true]

theorem limit_countdown_law (count id later : Term)
    (required : «limit_uses_rounded_count_to_update_the_pending_queue:requires/3» count id later = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «limit_uses_rounded_count_to_update_the_pending_queue:ensures/3»
        Erlang.program.fun_table depth count id later = .ok Term.true := by
  simp only [«limit_uses_rounded_count_to_update_the_pending_queue:requires/3», Term.true,
    Lynx.Except.andAlso_eq_true] at required
  obtain ⟨isFloat, finite⟩ := required
  obtain ⟨count, rfl⟩ := finite_float count isFloat
  let step : Term.FiniteFloat := { oneDepth with negative := true }
  have difference : «+/2» (.float count) (.float step) =
      primitiveResult (FiniteOperation.subtract.round count oneDepth) :=
    rounded_operation_matches .subtract count oneDepth
  change («+/2» (.float count) (.float step) >>= «is_float/1») = _ at finite
  rw [difference] at finite
  cases rounded : FiniteOperation.subtract.round count oneDepth with
  | none => simp [rounded, primitiveResult] at finite
  | some remaining =>
    refine ⟨0, fun depth _ => ?_⟩
    unfold «limit_uses_rounded_count_to_update_the_pending_queue:ensures/3» Lynx.apply
    change («+/2» (.float count) (.float step) >>= _) = _
    simp only [difference, rounded, primitiveResult, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok]
    have positive : «>/2» (.float remaining) (.float zeroDepth) =
        .ok (if 0 < remaining.toRat then Term.true else Term.false) := by
      rcases compare_zero_cases remaining.toRat with below | equal | above
      · have npos := Rat.not_lt.mpr (Rat.le_of_lt below)
        simp [«>/2», Term.compare_floats, zeroDepth, compareOfLessAndEq, below, npos]
      · simp [«>/2», Term.compare_floats, zeroDepth, compareOfLessAndEq, equal]
      · have nneg := Rat.not_lt.mpr (Rat.le_of_lt above)
        simp [«>/2», Term.compare_floats, zeroDepth, compareOfLessAndEq, above, nneg, Rat.ne_of_gt above]
    unfold zeroDepth at positive
    simp only [positive, Lynx.Except.ok_bind]
    have stepCount := limit_uses_rounded_countdown depth count remaining rounded
      (liveLimit id (number (.float count)) later) id
    have less := head_exhausted id (number (.float count)) (number (.float remaining)) later _
      (Or.inl rfl)
    have equal := head_exhausted id (number (.float count)) (number (.float remaining)) later _
      (Or.inr rfl)
    have greater := head_continues id (number (.float count)) (number (.float remaining)) later
    unfold flattenDispatch at stepCount
    simp only [liveLimit, number] at stepCount less equal greater
    rw [stepCount]
    rcases compare_zero_cases remaining.toRat with below | isZero | above
    · have npos := Rat.not_lt.mpr (Rat.le_of_lt below)
      simp [roundedOrder, below, npos, less, «=:=/2», Term.false]
    · simp [roundedOrder, isZero, equal, «=:=/2», Term.false]
    · have nneg := Rat.not_lt.mpr (Rat.le_of_lt above)
      simp [roundedOrder, above, nneg, Rat.ne_of_gt above, greater, «=:=/2», Term.true]

end Elixir.BeamJQ.ArithmeticLawsTest
