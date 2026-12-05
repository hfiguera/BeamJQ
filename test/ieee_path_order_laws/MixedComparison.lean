module

public import NestedComparison

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Comparison
open Elixir.BeamJQ.Number («double/1»)
open Elixir.BeamJQ.ObjectDeletionLawsTest (orderTerm number_order)
open Erlang.erlang

def smallestFloat : Term.FiniteFloat := ⟨true, 2046, 4503599627370495⟩
def largestFloat : Term.FiniteFloat := ⟨false, 2046, 4503599627370495⟩

/-- The conversion of a bare integer when its peer is a computed float. -/
inductive RoundedInteger (value : Int) where
  | below (bound : (value : Rat) < smallestFloat.toRat)
  | finite (rounded : Term.FiniteFloat)
      (lower : smallestFloat.toRat ≤ (value : Rat)) (upper : (value : Rat) ≤ largestFloat.toRat)
      (conversion : Term.FiniteFloat.ofInt value = some rounded)
  | above (bound : largestFloat.toRat < (value : Rat))

inductive MixedNumber where
  | bare (value : Int) (rounding : RoundedInteger value)
  | wrapped (value : Term.FiniteFloat)

def MixedNumber.encode : MixedNumber → Term
  | .bare value _ => .integer value
  | .wrapped value => wrappedFloat value

def roundedValue {value : Int} : RoundedInteger value → Term
  | .below _ => .atom "negative_infinity"
  | .finite rounded _ _ _ => .float rounded
  | .above _ => .atom "positive_infinity"

def mixedNumericOrder : MixedNumber → MixedNumber → Ordering
  | .bare left _, .bare right _ => compare left right
  | .wrapped left, .wrapped right => floatOrder left right
  | .bare _ (.below _), .wrapped _ => .lt
  | .bare _ (.finite left _ _ _), .wrapped right => floatOrder left right
  | .bare _ (.above _), .wrapped _ => .gt
  | .wrapped _, .bare _ (.below _) => .gt
  | .wrapped left, .bare _ (.finite right _ _ _) => floatOrder left right
  | .wrapped _, .bare _ (.above _) => .lt

private theorem rat_order_flags (left right : Rat) :
    (Term.Compare.ratCompare left right).isLT = decide (left < right) ∧
      (Term.Compare.ratCompare left right).isGT = decide (right < left) := by
  by_cases less : left < right
  · have notGreater : ¬right < left := Rat.not_lt.mpr (Rat.le_of_lt less)
    simp [Term.Compare.ratCompare, compareOfLessAndEq, less, notGreater]
  · by_cases equal : left = right
    · subst right
      simp [Term.Compare.ratCompare, compareOfLessAndEq]
    · have greater : right < left := Rat.lt_iff_le_and_ne.mpr ⟨Rat.not_lt.mp less, Ne.symm equal⟩
      simp [Term.Compare.ratCompare, compareOfLessAndEq, less, equal, greater]

private theorem extremes_ordered : smallestFloat.toRat < largestFloat.toRat := by decide +kernel

theorem integer_double_matches_rounding (value : Int) (rounding : RoundedInteger value) :
    «double/1» (.integer value) = .ok (roundedValue rounding) := by
  have below : «</2» (.integer value) (.float smallestFloat) =
      .ok (if (value : Rat) < smallestFloat.toRat then Term.true else Term.false) := by
    rw [«</2», Term.compare_step]
    simp [Term.Compare.compareStep, (rat_order_flags value smallestFloat.toRat).1]
  have above : «>/2» (.integer value) (.float largestFloat) =
      .ok (if largestFloat.toRat < (value : Rat) then Term.true else Term.false) := by
    rw [«>/2», Term.compare_step]
    simp [Term.Compare.compareStep, (rat_order_flags value largestFloat.toRat).2]
  unfold «double/1»
  change Lynx.Except.guard _ _ _ = _
  simp only [smallestFloat, largestFloat] at below above
  cases rounding with
  | below bound =>
    have notAbove : ¬largestFloat.toRat < (value : Rat) :=
      Rat.not_lt.mpr (Rat.le_trans (Rat.le_of_lt bound) (Rat.le_of_lt extremes_ordered))
    simp only [smallestFloat, largestFloat] at bound notAbove
    simp [Term.isMember, below, above, notAbove, bound, roundedValue, Term.true, Term.false]
  | finite rounded lower upper converted =>
    simp only [smallestFloat, largestFloat] at lower upper
    simp [Term.isMember, below, above, Rat.not_lt.mpr lower, Rat.not_lt.mpr upper,
      «float/1», converted, roundedValue, Term.false]
  | above bound =>
    simp only [largestFloat] at bound
    simp [Term.isMember, above, bound, roundedValue, Term.true]

theorem mixed_numbers_match_order (left right : MixedNumber) :
    Elixir.BeamJQ.Number.«compare/2» left.encode right.encode = .ok (orderTerm (mixedNumericOrder left right)) := by
  cases left with
  | bare left leftRound =>
    cases right with
    | bare right _ => exact number_order left right
    | wrapped right =>
      unfold MixedNumber.encode Elixir.BeamJQ.Number.«compare/2»
      change («double/1» (.integer left) >>= fun a =>
        «double/1» (wrappedFloat right) >>= fun b => Elixir.BeamJQ.Number.«order/2» a b) = _
      rw [integer_double_matches_rounding left leftRound, Lynx.Except.ok_bind,
        wrapped_float_double, Lynx.Except.ok_bind]
      cases leftRound with
      | below _ => unfold Elixir.BeamJQ.Number.«order/2»; rfl
      | finite rounded _ _ _ => exact finite_float_values_order rounded right
      | above _ => unfold Elixir.BeamJQ.Number.«order/2»; rfl
  | wrapped left =>
    cases right with
    | wrapped right => exact wrapped_floats_compare left right
    | bare right rightRound =>
      unfold MixedNumber.encode Elixir.BeamJQ.Number.«compare/2»
      change («double/1» (wrappedFloat left) >>= fun a =>
        «double/1» (.integer right) >>= fun b => Elixir.BeamJQ.Number.«order/2» a b) = _
      rw [wrapped_float_double, Lynx.Except.ok_bind,
        integer_double_matches_rounding right rightRound, Lynx.Except.ok_bind]
      cases rightRound with
      | below _ => unfold Elixir.BeamJQ.Number.«order/2»; rfl
      | finite rounded _ _ _ => exact finite_float_values_order left rounded
      | above _ => unfold Elixir.BeamJQ.Number.«order/2»; rfl

def mixedOrder : NumericOrder MixedNumber where
  encode := MixedNumber.encode
  compare := mixedNumericOrder
  rank := fun value => by cases value <;> rfl
  compares := mixed_numbers_match_order

private theorem fixture_conversion (value : Int) (bits : Nat) (encoded : (Float.Model.ofInt value).toBits.toNat = bits)
    (finite : bits / 2 ^ 52 % 2048 < 2047) :
    Term.FiniteFloat.ofInt value = some
      ⟨bits / 2 ^ 63 != 0, ⟨bits / 2 ^ 52 % 2048, finite⟩,
        ⟨bits % 2 ^ 52, Nat.mod_lt _ (by decide)⟩⟩ := by
  unfold Term.FiniteFloat.ofInt
  dsimp only
  split
  · simp only [encoded]
  · rename_i impossible
    exact (impossible (by simpa only [encoded] using finite)).elim

private def roundedFixture : Term.FiniteFloat := ⟨false, 1076, 0⟩

private def bareFixture : MixedNumber :=
  .bare 9007199254740993 (.finite roundedFixture (by decide +kernel) (by decide +kernel)
    (fixture_conversion _ (1076 * 2^52) (by decide +kernel) (by decide +kernel)))

private def zeroFixture : MixedNumber :=
  .bare 0 (.finite ⟨false, 0, 0⟩ (by decide +kernel) (by decide +kernel)
    (fixture_conversion _ 0 (by decide +kernel) (by decide +kernel)))

private def oneFixture : MixedNumber :=
  .bare 1 (.finite ⟨false, 1023, 0⟩ (by decide +kernel) (by decide +kernel)
    (fixture_conversion _ (1023 * 2^52) (by decide +kernel) (by decide +kernel)))

theorem mixed_numeric_ties_law :
    «mixed_numeric_ties_continue_to_the_next_element:ensures/0» = .ok Term.true := by
  let left := ArrayScalar.array true [.null, .array false [.number bareFixture, .number zeroFixture]]
  let right := ArrayScalar.array false [.null, .array true [.number (.wrapped roundedFixture), .number oneFixture]]
  have forward : referenceCompare mixedOrder.compare left right 0 = some .lt := by
    simp [left, right, referenceCompare, referenceArray, ArrayScalar.rank, mixedOrder, mixedNumericOrder,
      floatOrder, compareOfLessAndEq, bareFixture, zeroFixture, oneFixture] <;> decide +kernel
  have backward : referenceCompare mixedOrder.compare right left 0 = some .gt := by
    simp [left, right, referenceCompare, referenceArray, ArrayScalar.rank, mixedOrder, mixedNumericOrder,
      floatOrder, compareOfLessAndEq, bareFixture, zeroFixture, oneFixture] <;> decide +kernel
  have first := nested_comparison_matches mixedOrder left right 0
  have second := nested_comparison_matches mixedOrder right left 0
  rw [forward] at first
  rw [backward] at second
  simp only [Int.natCast_zero] at first second
  unfold «mixed_numeric_ties_continue_to_the_next_element:ensures/0» «compare_bounded/2»
  change («compare/4» (left.encode mixedOrder.encode) (right.encode mixedOrder.encode) (.integer 0) (.atom "ordering") >>= _) = _
  simp only [first, Lynx.Except.ok_bind, comparisonTerm, orderTerm, «=:=/2»]
  change («compare/4» (right.encode mixedOrder.encode) (left.encode mixedOrder.encode) (.integer 0) (.atom "ordering") >>= _) = _
  rw [second]
  rfl

end Elixir.BeamJQ.IEEEPathOrderLawsTest
