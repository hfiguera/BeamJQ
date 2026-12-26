module

public import MixedOrder
public import NestedComparison

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Comparison
open Elixir.BeamJQ.Number («double/1»)
open Elixir.BeamJQ.ObjectDeletionLawsTest (orderTerm number_order)
open Erlang.erlang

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
