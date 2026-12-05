module

public import ProductionSort
import all MixedComparison

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Ordering
open Elixir.BeamJQ.ObjectDeletionLawsTest (orderTerm)
open Erlang.erlang Erlang.lists

private def lowerInteger : MixedNumber :=
  .bare 9007199254740992 (.finite roundedFixture (by decide +kernel) (by decide +kernel)
    (fixture_conversion _ (1076 * 2^52) (by decide +kernel) (by decide +kernel)))

private def bareTwo : MixedNumber :=
  .bare 2 (.finite ⟨false, 1024, 0⟩ (by decide +kernel) (by decide +kernel)
    (fixture_conversion _ (1024 * 2^52) (by decide +kernel) (by decide +kernel)))

private def lowerKey := ArrayScalar.array true [.number lowerInteger, .number bareTwo]
private def higherKey := ArrayScalar.array true [.number bareFixture, .number zeroFixture]
private def roundedKey := ArrayScalar.array true [.number (.wrapped roundedFixture), .number bareOne]

private def encodeKey (value : ArrayScalar MixedNumber) : Term := value.encode mixedOrder.encode

private theorem key_order (left right : ArrayScalar MixedNumber) (result : Ordering)
    (modeled : referenceCompare mixedOrder.compare left right 0 = some result) :
    Elixir.BeamJQ.Comparison.«compare_bounded/2» (encodeKey left) (encodeKey right) = .ok (orderTerm result) := by
  have compared := nested_comparison_matches mixedOrder left right 0
  rw [modeled] at compared
  exact compared

local macro "concrete_order" : tactic =>
  `(tactic|
    simp [lowerKey, higherKey, roundedKey, referenceCompare, referenceArray, ArrayScalar.rank, mixedOrder,
      mixedNumericOrder, MixedNumber.double, doubleOrder, DoubleKey.ofRounding, floatOrder,
      compareOfLessAndEq, lowerInteger, bareTwo, bareFixture, zeroFixture, bareOne] <;> decide +kernel)

private theorem lower_before_higher :
    Elixir.BeamJQ.Comparison.«compare_bounded/2» (encodeKey lowerKey) (encodeKey higherKey) = .ok (.atom "lt") :=
  key_order _ _ .lt (by concrete_order)

private theorem higher_before_rounded :
    Elixir.BeamJQ.Comparison.«compare_bounded/2» (encodeKey higherKey) (encodeKey roundedKey) = .ok (.atom "lt") :=
  key_order _ _ .lt (by concrete_order)

private theorem rounded_before_lower :
    Elixir.BeamJQ.Comparison.«compare_bounded/2» (encodeKey roundedKey) (encodeKey lowerKey) = .ok (.atom "lt") :=
  key_order _ _ .lt (by concrete_order)

theorem strict_key_cycle_law :
    «rounded_numeric_keys_can_form_a_strict_comparison_cycle:ensures/0» = .ok Term.true := by
  unfold «rounded_numeric_keys_can_form_a_strict_comparison_cycle:ensures/0» «cyclic_keys_compare_forward?/0» «cyclic_keys/0»
  change (do
    let a ← Elixir.BeamJQ.Comparison.«compare_bounded/2» (encodeKey lowerKey) (encodeKey higherKey)
    Lynx.Except.andAlso
      (Lynx.Except.andAlso («==/2» a (.atom "lt")) (do
        let b ← Elixir.BeamJQ.Comparison.«compare_bounded/2» (encodeKey higherKey) (encodeKey roundedKey)
        «==/2» b (.atom "lt"))) (do
      let c ← Elixir.BeamJQ.Comparison.«compare_bounded/2» (encodeKey roundedKey) (encodeKey lowerKey)
      «==/2» c (.atom "lt"))) = _
  simp only [lower_before_higher, higher_before_rounded, rounded_before_lower, Lynx.Except.ok_bind]
  rfl

theorem cyclic_sort_law (first second third : Term) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «sort_by_with_cyclic_keys_follows_the_otp_sort:ensures/3»
        Erlang.program.fun_table depth first second third = .ok Term.true := by
  refine ⟨0, fun depth _ => ?_⟩
  let d := comparisonDispatch depth
  let x := keyValue (encodeKey roundedKey) first
  let y := keyValue (encodeKey higherKey) second
  let z := keyValue (encodeKey lowerKey) third
  have roundedAfterHigher := key_order roundedKey higherKey .gt (by concrete_order)
  have higherAfterLower := key_order higherKey lowerKey .gt (by concrete_order)
  have xy : d.pure sortComparator #[x, y] = .ok Term.false :=
    production_order_comparator _ _ _ _ _ _ roundedAfterHigher
  have yz : d.pure sortComparator #[y, z] = .ok Term.false :=
    production_order_comparator _ _ _ _ _ _ higherAfterLower
  have arranged : «sort/2» d sortComparator (.list [x, y, z]) = .ok (.list [z, y, x]) := by
    unfold «sort/2»
    change (d.pure sortComparator #[x, y] >>= _) = _
    rw [xy, Lynx.Except.ok_bind, «fsplit_2/6».eq_def]
    change (d.pure sortComparator #[y, z] >>= _) = _
    rw [yz, Lynx.Except.ok_bind]
    change «fsplit_2/6» d z y sortComparator .nil (.cons x .nil) .nil = _
    rw [«fsplit_2/6».eq_def]
    change «fmergel/4» d (.list [.list [z, y, x]]) .nil sortComparator (.atom "desc") = _
    rw [«fmergel/4».eq_def]
    rfl
  unfold Lynx.apply «sort_by_with_cyclic_keys_follows_the_otp_sort:ensures/3»
  change («order_by/3» d (.atom "sort") (.list [first, second, third])
    (.tuple #[.atom "array", .list [encodeKey roundedKey, encodeKey higherKey, encodeKey lowerKey]]) >>= _) = _
  rw [order_by_zips, «sort_entries/2»]
  change Lynx.Except.tryWith («sort/2» d sortComparator (.list [x, y, z]) >>= _) _ _ >>= _ = _
  rw [arranged, Lynx.Except.ok_bind]
  simp [«collect/2», «sorted_values/1», x, y, z, keyValue, «=:=/2»]

end Elixir.BeamJQ.IEEEPathOrderLawsTest
