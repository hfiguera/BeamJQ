module

public import FlattenDepth
public import Elixir.BeamJQ.Evaluator.Core

@[expose] public section

namespace Elixir.BeamJQ.ArithmeticLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core
open Erlang.erlang

theorem add_step (depth : Nat) (current : Term.FiniteFloat) (step : NumericDepth) :
    Elixir.BeamJQ.Operators.«binary/3» (flattenDispatch depth) (.atom "add")
      (number (.float current)) step.encode =
      .ok (numericResult (arithmeticValue current.negative (current.add step.float))) := by
  have addition := binary_finite_values depth .add current step.float (by intro bad; cases bad)
  unfold Elixir.BeamJQ.Number.«binary/3» at addition
  simp only [depth_double (.wrapped current), depth_double (.wrapped step.float),
    show number (.float current) = (NumericDepth.wrapped current).encode from rfl,
    show number (.float step.float) = (NumericDepth.wrapped step.float).encode from rfl,
    FiniteOperation.encode, FiniteOperation.round, FiniteOperation.overflowNegative,
    Lynx.Except.ok_bind] at addition
  have runtime : Elixir.BeamJQ.Number.«binary/3» (flattenDispatch depth) (.atom "add")
      (number (.float current)) step.encode =
      .ok (numericResult (arithmeticValue current.negative (current.add step.float))) := by
    unfold Elixir.BeamJQ.Number.«binary/3»
    rw [show Elixir.BeamJQ.Number.«double/1» (number (.float current)) =
      .ok (.float current) from depth_double (.wrapped current),
      Lynx.Except.ok_bind, depth_double step, Lynx.Except.ok_bind]
    exact addition
  unfold Elixir.BeamJQ.Operators.«binary/3»
  cases step <;> simp only [NumericDepth.encode, number] at runtime ⊢
  all_goals
    first
    | change (Elixir.BeamJQ.Number.«binary/3» _ (.atom "add") _ (.integer 0) >>= _) = _
    | change (Elixir.BeamJQ.Number.«binary/3» _ (.atom "add") _ (.integer 1) >>= _) = _
    | rename_i value
      change (Elixir.BeamJQ.Number.«binary/3» _ (.atom "add") _
        (.tuple #[.atom "number", .float value]) >>= _) = _
    rw [runtime, Lynx.Except.ok_bind]
    cases current.add _ <;> rfl

private theorem float_primitive_add (current step : Term.FiniteFloat) :
    «+/2» (.float current) (.float step) = primitiveResult (current.add step) :=
  rounded_operation_matches .add current step

theorem range_step_law (current step : Term)
    (required : «stepped_range_uses_rounded_binary64_addition:requires/2» current step = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «stepped_range_uses_rounded_binary64_addition:ensures/2»
        Erlang.program.fun_table depth current step = .ok Term.true := by
  simp only [«stepped_range_uses_rounded_binary64_addition:requires/2», Term.true,
    Lynx.Except.andAlso_eq_true] at required
  obtain ⟨⟨currentFloat, stepFloat⟩, finite⟩ := required
  obtain ⟨current, rfl⟩ := finite_float current currentFloat
  obtain ⟨step, rfl⟩ := finite_float step stepFloat
  change («+/2» (.float current) (.float step) >>= «is_float/1») = _ at finite
  rw [float_primitive_add] at finite
  cases rounded : current.add step with
  | none => simp [rounded, primitiveResult] at finite
  | some sum =>
    refine ⟨0, fun depth _ => ?_⟩
    unfold Lynx.apply «stepped_range_uses_rounded_binary64_addition:ensures/2» «range_successor/2»
    change (Elixir.BeamJQ.Operators.«binary/3» (flattenDispatch depth) (.atom "add")
      (number (.float current)) (NumericDepth.wrapped step).encode >>= _) = _
    rw [add_step, Lynx.Except.ok_bind, float_primitive_add]
    simp [NumericDepth.float, rounded, primitiveResult, arithmeticValue, numericResult, number, «=:=/2»]

theorem unit_range_step_law (current : Term)
    (required : «unit_range_adds_one_to_the_current_number:requires/1» current = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «unit_range_adds_one_to_the_current_number:ensures/1»
        Erlang.program.fun_table depth current = .ok Term.true := by
  simp only [«unit_range_adds_one_to_the_current_number:requires/1», Term.true,
    Lynx.Except.andAlso_eq_true] at required
  obtain ⟨currentFloat, finite⟩ := required
  obtain ⟨current, rfl⟩ := finite_float current currentFloat
  change («+/2» (.float current) (.float oneDepth) >>= «is_float/1») = _ at finite
  rw [float_primitive_add] at finite
  cases rounded : current.add oneDepth with
  | none => simp [rounded, primitiveResult] at finite
  | some sum =>
    refine ⟨0, fun depth _ => ?_⟩
    unfold Lynx.apply «unit_range_adds_one_to_the_current_number:ensures/1» «range_successor/2»
    change (Elixir.BeamJQ.Operators.«binary/3» (flattenDispatch depth) (.atom "add")
      (number (.float current)) NumericDepth.one.encode >>= _) = _
    rw [add_step, Lynx.Except.ok_bind, float_primitive_add]
    have literalSum : current.add ⟨false, 1023, 0⟩ = some sum := rounded
    simp [NumericDepth.float, rounded, literalSum, primitiveResult, arithmeticValue, numericResult, number, «=:=/2»]

private theorem wrapped_compare (current bound : Term.FiniteFloat) :
    Elixir.BeamJQ.Comparison.«compare/2» (number (.float current)) (number (.float bound)) =
      .ok (.atom (if current.toRat < bound.toRat then "lt"
        else if current.toRat = bound.toRat then "eq" else "gt")) := by
  unfold Elixir.BeamJQ.Comparison.«compare/2»
  rw [Elixir.BeamJQ.Comparison.«compare/4».eq_def]
  have rank (value : Term.FiniteFloat) :
      Elixir.BeamJQ.Comparison.«rank/1» (number (.float value)) = .ok (.integer 3) := rfl
  simp [rank, «/=/2», Elixir.BeamJQ.Comparison.«same_type/5», Term.true, Term.false]
  change Elixir.BeamJQ.Number.«compare/2» (number (.float current)) (number (.float bound)) = _
  unfold Elixir.BeamJQ.Number.«compare/2»
  change (Elixir.BeamJQ.Number.«double/1» (number (.float current)) >>= fun left =>
    Elixir.BeamJQ.Number.«double/1» (number (.float bound)) >>= fun right =>
    Elixir.BeamJQ.Number.«order/2» left right) = _
  rw [show Elixir.BeamJQ.Number.«double/1» (number (.float current)) =
      .ok (.float current) from depth_double (.wrapped current), Lynx.Except.ok_bind,
    show Elixir.BeamJQ.Number.«double/1» (number (.float bound)) =
      .ok (.float bound) from depth_double (.wrapped bound), Lynx.Except.ok_bind]
  unfold Elixir.BeamJQ.Number.«order/2»
  by_cases below : current.toRat < bound.toRat <;> by_cases equal : current.toRat = bound.toRat <;>
    simp [«==/2», «</2», Term.compare_floats, compareOfLessAndEq, below, equal, Term.true, Term.false]

theorem range_boundary_law (current bound step : Term)
    (required : «stepped_range_stops_at_the_directional_boundary:requires/3» current bound step = .ok Term.true) :
    «stepped_range_stops_at_the_directional_boundary:ensures/3» current bound step = .ok Term.true := by
  simp only [«stepped_range_stops_at_the_directional_boundary:requires/3», Term.true,
    Lynx.Except.andAlso_eq_true] at required
  obtain ⟨current, rfl⟩ := finite_float current required.1
  obtain ⟨bound, rfl⟩ := finite_float bound required.2
  unfold «stepped_range_stops_at_the_directional_boundary:ensures/3» «range_finished?/3»
  have compared := wrapped_compare current bound
  unfold number at compared
  simp only [compared, Lynx.Except.ok_bind]
  by_cases below : current.toRat < bound.toRat <;> by_cases equal : current.toRat = bound.toRat <;>
    simp [«=</2», «>=/2», «/=/2», «=:=/2», Term.compare_floats, compareOfLessAndEq,
      below, equal, Term.true, Term.false]

end Elixir.BeamJQ.ArithmeticLawsTest
