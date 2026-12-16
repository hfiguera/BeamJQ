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

theorem fixture_conversion (value : Int) (bits : Nat) (encoded : (Float.Model.ofInt value).toBits.toNat = bits)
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

def bareOne : MixedNumber :=
  .bare 1 (.finite ⟨false, 1023, 0⟩ (by decide +kernel) (by decide +kernel)
    (fixture_conversion _ (1023 * 2^52) (by decide +kernel) (by decide +kernel)))

theorem mixed_numeric_ties_law (tagged : Bool) :
    «mixed_numeric_ties_continue_to_the_next_element:ensures/1» (if tagged then Term.true else Term.false) = .ok Term.true := by
  let left := ArrayScalar.array tagged [.null, .array false [.number bareFixture, .number zeroFixture]]
  let right := ArrayScalar.array false [.null, .array true [.number (.wrapped roundedFixture), .number bareOne]]
  have forward : referenceCompare mixedOrder.compare left right 0 = some .lt := by
    simp [left, right, referenceCompare, referenceArray, ArrayScalar.rank, mixedOrder, mixedNumericOrder, MixedNumber.double,
      doubleOrder, DoubleKey.ofRounding, floatOrder, compareOfLessAndEq, bareFixture, zeroFixture, bareOne] <;> decide +kernel
  have backward : referenceCompare mixedOrder.compare right left 0 = some .gt := by
    simp [left, right, referenceCompare, referenceArray, ArrayScalar.rank, mixedOrder, mixedNumericOrder, MixedNumber.double,
      doubleOrder, DoubleKey.ofRounding, floatOrder, compareOfLessAndEq, bareFixture, zeroFixture, bareOne] <;> decide +kernel
  have first := nested_comparison_matches mixedOrder left right 0
  have second := nested_comparison_matches mixedOrder right left 0
  rw [forward] at first
  rw [backward] at second
  simp only [Int.natCast_zero] at first second
  unfold «mixed_numeric_ties_continue_to_the_next_element:ensures/1» «compare_bounded/2»
  cases tagged <;> {
    change («compare/4» (left.encode mixedOrder.encode) (right.encode mixedOrder.encode) (.integer 0) (.atom "ordering") >>= _) = _
    simp only [first, Lynx.Except.ok_bind, comparisonTerm, orderTerm, «=:=/2»]
    change («compare/4» (right.encode mixedOrder.encode) (left.encode mixedOrder.encode) (.integer 0) (.atom "ordering") >>= _) = _
    rw [second]
    rfl
  }

def nonfiniteKey (value : MixedNumber) (trailing : Bool) : ArrayScalar MixedNumber :=
  .array false [.null, .array false [.number value, if trailing then .yes else .no]]

def wrappedZero : MixedNumber := .wrapped ⟨false, 0, 0⟩

theorem nested_nonfinite_order_law (trailing : Bool) :
    «nested_nonfinite_order_uses_the_numeric_then_trailing_key:ensures/1» (if trailing then Term.true else Term.false) = .ok Term.true := by
  have comparison (left right : ArrayScalar MixedNumber)
      (less : referenceCompare mixedOrder.compare left right 0 = some .lt) :
      «compare_bounded/2» (left.encode mixedOrder.encode) (right.encode mixedOrder.encode) = .ok (.atom "lt") := by
    unfold «compare_bounded/2»
    have result := nested_comparison_matches mixedOrder left right 0
    rw [less] at result
    exact result
  unfold «nested_nonfinite_order_uses_the_numeric_then_trailing_key:ensures/1»
  cases trailing
  · change («compare_bounded/2» ((nonfiniteKey .nan false).encode mixedOrder.encode)
      ((nonfiniteKey .nan false).encode mixedOrder.encode) >>= _) = _
    rw [comparison _ _ rfl, Lynx.Except.ok_bind]
    change («compare_bounded/2» ((nonfiniteKey .positiveInfinity false).encode mixedOrder.encode)
      ((nonfiniteKey .positiveInfinity true).encode mixedOrder.encode) >>= _) = _
    rw [comparison _ _ rfl, Lynx.Except.ok_bind]
    change («compare_bounded/2» ((nonfiniteKey .negativeInfinity false).encode mixedOrder.encode)
      ((nonfiniteKey wrappedZero false).encode mixedOrder.encode) >>= _) = _
    rw [comparison _ _ rfl]
    rfl
  · change («compare_bounded/2» ((nonfiniteKey .nan true).encode mixedOrder.encode)
      ((nonfiniteKey .nan false).encode mixedOrder.encode) >>= _) = _
    rw [comparison _ _ rfl, Lynx.Except.ok_bind]
    change («compare_bounded/2» ((nonfiniteKey .positiveInfinity false).encode mixedOrder.encode)
      ((nonfiniteKey .positiveInfinity true).encode mixedOrder.encode) >>= _) = _
    rw [comparison _ _ rfl, Lynx.Except.ok_bind]
    change («compare_bounded/2» ((nonfiniteKey .negativeInfinity true).encode mixedOrder.encode)
      ((nonfiniteKey wrappedZero false).encode mixedOrder.encode) >>= _) = _
    rw [comparison _ _ rfl]
    rfl

end Elixir.BeamJQ.IEEEPathOrderLawsTest
