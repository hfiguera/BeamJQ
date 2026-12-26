module

public import NumberOrder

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

inductive DoubleKey where
  | finite (value : Term.FiniteFloat)
  | negativeInfinity
  | positiveInfinity
  | nan

def DoubleKey.encode : DoubleKey → Term
  | .finite value => .float value
  | .negativeInfinity => .atom "negative_infinity"
  | .positiveInfinity => .atom "positive_infinity"
  | .nan => .atom "nan"

def DoubleKey.ofRounding {value : Int} : RoundedInteger value → DoubleKey
  | .below _ => .negativeInfinity
  | .finite rounded _ _ _ => .finite rounded
  | .above _ => .positiveInfinity

def doubleOrder : DoubleKey → DoubleKey → Ordering
  | .nan, _ => .lt
  | _, .nan => .gt
  | .negativeInfinity, .negativeInfinity | .positiveInfinity, .positiveInfinity => .eq
  | .negativeInfinity, _ | _, .positiveInfinity => .lt
  | .positiveInfinity, _ | _, .negativeInfinity => .gt
  | .finite left, .finite right => floatOrder left right

inductive MixedNumber where
  | bare (value : Int) (rounding : RoundedInteger value)
  | wrapped (value : Term.FiniteFloat)
  | negativeInfinity
  | positiveInfinity
  | nan

def MixedNumber.double : MixedNumber → DoubleKey
  | .bare _ rounded => DoubleKey.ofRounding rounded
  | .wrapped value => .finite value
  | .negativeInfinity => .negativeInfinity
  | .positiveInfinity => .positiveInfinity
  | .nan => .nan

def MixedNumber.encode : MixedNumber → Term
  | .bare value _ => .integer value
  | number => .tuple #[.atom "number", number.double.encode]

def roundedValue {value : Int} (rounding : RoundedInteger value) : Term :=
  (DoubleKey.ofRounding rounding).encode

def mixedNumericOrder : MixedNumber → MixedNumber → Ordering
  | .bare left _, .bare right _ => compare left right
  | left, right => doubleOrder left.double right.double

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
    simp [Term.isMember, below, above, notAbove, bound, roundedValue, DoubleKey.ofRounding, DoubleKey.encode, Term.true, Term.false]
  | finite rounded lower upper converted =>
    simp only [smallestFloat, largestFloat] at lower upper
    simp [Term.isMember, below, above, Rat.not_lt.mpr lower, Rat.not_lt.mpr upper,
      «float/1», converted, roundedValue, DoubleKey.ofRounding, DoubleKey.encode, Term.false]
  | above bound =>
    simp only [largestFloat] at bound
    simp [Term.isMember, above, bound, roundedValue, DoubleKey.ofRounding, DoubleKey.encode, Term.true]

private theorem double_keys_match_order (left right : DoubleKey) :
    Elixir.BeamJQ.Number.«order/2» left.encode right.encode = .ok (orderTerm (doubleOrder left right)) := by
  cases left <;> cases right
  case finite.finite left right => exact finite_float_values_order left right
  all_goals unfold Elixir.BeamJQ.Number.«order/2»; rfl

private theorem mixed_number_double (number : MixedNumber) :
    «double/1» number.encode = .ok number.double.encode := by
  cases number with
  | bare value rounding => exact integer_double_matches_rounding value rounding
  | wrapped value => exact wrapped_float_double value
  | negativeInfinity | positiveInfinity | nan => unfold «double/1»; rfl

theorem mixed_numbers_match_order (left right : MixedNumber) :
    Elixir.BeamJQ.Number.«compare/2» left.encode right.encode = .ok (orderTerm (mixedNumericOrder left right)) := by
  have compareAsDoubles (left right : MixedNumber)
      (branch : Elixir.BeamJQ.Number.«compare/2» left.encode right.encode =
        («double/1» left.encode >>= fun a =>
          «double/1» right.encode >>= fun b => Elixir.BeamJQ.Number.«order/2» a b))
      (model : mixedNumericOrder left right = doubleOrder left.double right.double) :
      Elixir.BeamJQ.Number.«compare/2» left.encode right.encode = .ok (orderTerm (mixedNumericOrder left right)) := by
    rw [branch, mixed_number_double, Lynx.Except.ok_bind, mixed_number_double, Lynx.Except.ok_bind, model]
    exact double_keys_match_order left.double right.double
  cases left <;> cases right
  case bare.bare left _ right _ => exact number_order left right
  all_goals apply compareAsDoubles <;> first | rfl | (unfold Elixir.BeamJQ.Number.«compare/2»; rfl)

def mixedOrder : NumericOrder MixedNumber where
  encode := MixedNumber.encode
  compare := mixedNumericOrder
  rank := fun value => by cases value <;> rfl
  compares := mixed_numbers_match_order

end Elixir.BeamJQ.IEEEPathOrderLawsTest
