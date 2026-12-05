module

public import FlattenDepth

@[expose] public section

namespace Elixir.BeamJQ.ArithmeticLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Evaluator.Search
open Erlang.erlang

def nthCounterResult (remaining : Term.FiniteFloat) : Term :=
  if remaining.toRat < 0 then .atom "select" else .tuple #[.atom "continue", number (.float remaining)]

theorem nth_uses_rounded_countdown (depth : Nat) (index remaining : Term.FiniteFloat)
    (rounded : FiniteOperation.subtract.round index oneDepth = some remaining) :
    «step_index/1» (flattenDispatch depth) (number (.float index)) = .ok (nthCounterResult remaining) := by
  have subtract := subtract_depth depth (.wrapped index)
  change Elixir.BeamJQ.Operators.«binary/3» (flattenDispatch depth) (.atom "subtract")
    (number (.float index)) (.integer 1) = _ at subtract
  unfold decreaseByOne NumericDepth.float at subtract
  rw [rounded] at subtract
  change _ = Except.ok (numericResult (.float remaining)) at subtract
  unfold «step_index/1»
  rw [subtract, Lynx.Except.ok_bind]
  change (Elixir.BeamJQ.Comparison.«compare/2» (number (.float remaining)) (.integer 0) >>= _) = _
  rw [compare_wrapped_to_zero, Lynx.Except.ok_bind]
  by_cases negative : remaining.toRat < 0 <;> by_cases zero : remaining.toRat = 0 <;>
    simp [nthCounterResult, negative, zero, «==/2», Term.true, Term.false]

theorem nth_counter_law (index : Term)
    (required : «nth_counter_uses_the_rounded_difference:requires/1» index = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «nth_counter_uses_the_rounded_difference:ensures/1» Erlang.program.fun_table depth index =
        .ok Term.true := by
  simp only [«nth_counter_uses_the_rounded_difference:requires/1», Term.true,
    Lynx.Except.andAlso_eq_true] at required
  obtain ⟨isFloat, finite⟩ := required
  obtain ⟨index, rfl⟩ := finite_float index isFloat
  let step : Term.FiniteFloat := { oneDepth with negative := true }
  have difference : «+/2» (.float index) (.float step) =
      primitiveResult (FiniteOperation.subtract.round index oneDepth) := by
    exact rounded_operation_matches .subtract index oneDepth
  change («+/2» (.float index) (.float step) >>= «is_float/1») = _ at finite
  rw [difference] at finite
  cases rounded : FiniteOperation.subtract.round index oneDepth with
  | none => simp [rounded, primitiveResult] at finite
  | some remaining =>
    refine ⟨0, fun depth _ => ?_⟩
    unfold «nth_counter_uses_the_rounded_difference:ensures/1» Lynx.apply
    change («+/2» (.float index) (.float step) >>= _) = _
    simp only [difference, rounded, primitiveResult, Lynx.Except.ok_bind]
    have negative : «</2» (.float remaining) (.float zeroDepth) =
        .ok (if remaining.toRat < 0 then Term.true else Term.false) := by
      by_cases below : remaining.toRat < 0 <;> by_cases zero : remaining.toRat = 0 <;>
        simp [«</2», Term.compare_floats, zeroDepth, compareOfLessAndEq, below, zero]
    unfold zeroDepth at negative
    simp only [negative, Lynx.Except.ok_bind]
    have stepped := nth_uses_rounded_countdown depth index remaining rounded
    unfold flattenDispatch number at stepped
    by_cases below : remaining.toRat < 0 <;>
      simp [below, Term.true, Term.false, nthCounterResult] at stepped ⊢ <;>
      rw [stepped] <;> simp [«=:=/2», number]

end Elixir.BeamJQ.ArithmeticLawsTest
