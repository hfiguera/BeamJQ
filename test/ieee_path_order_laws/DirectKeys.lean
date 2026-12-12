module

public import ProductionSort

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Ordering
open Elixir.BeamJQ.ObjectDeletionLawsTest (orderTerm)
open Erlang.erlang

private theorem direct_shape (key : Term) (valid : «direct_key?/1» key = .ok Term.true) :
    (∃ n, key = .integer n) ∨ (∃ bytes, key = binaryTerm bytes) := by
  cases key <;> simp [«direct_key?/1», «is_integer/1», «is_binary/1», Term.true, Term.false] at valid
  · exact .inl ⟨_, rfl⟩
  · rename_i bytes bits validBits
    obtain ⟨bits, limit⟩ := bits
    cases bits with
    | zero => exact .inr ⟨bytes, rfl⟩
    | succ bits => simp at valid

private theorem direct_comparison (a b : ArrayScalar Int) (result : Ordering)
    (reference : referenceCompare integerOrder.compare a b 1 = some result) :
    Elixir.BeamJQ.Comparison.«compare_bounded/2»
      ((ArrayScalar.array true [a]).encode integerOrder.encode)
      ((ArrayScalar.array true [b]).encode integerOrder.encode) = .ok (orderTerm result) := by
  have step := nested_comparison_matches integerOrder (.array true [a]) (.array true [b]) 0
  have model : referenceCompare integerOrder.compare (.array true [a]) (.array true [b]) 0 =
      some result := by
    simp [referenceCompare, referenceArray, reference]
    cases result <;> rfl
  rw [model] at step
  exact step

private theorem direct_result (left right : Term)
    (a : «direct_key?/1» left = .ok Term.true) (b : «direct_key?/1» right = .ok Term.true) :
    Elixir.BeamJQ.Comparison.«compare_bounded/2» (.tuple #[.atom "array", .list [left]])
      (.tuple #[.atom "array", .list [right]]) =
        .ok (orderTerm (Term.compare (left.fuel right) left right)) := by
  rcases direct_shape left a with ⟨i, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases direct_shape right b with ⟨j, rfl⟩ | ⟨y, rfl⟩
  · rw [Term.compare_integers]
    exact direct_comparison (.number i) (.number j) (compare i j) (by simp [referenceCompare, integerOrder])
  · exact direct_comparison (.number i) (.binary y) .lt (by simp [referenceCompare, ArrayScalar.rank] <;> decide)
  · exact direct_comparison (.binary x) (.number j) .gt (by simp [referenceCompare, ArrayScalar.rank] <;> decide)
  · exact direct_comparison (.binary x) (.binary y) (scalarBinaryOrder x y) (by simp [referenceCompare])

theorem direct_key_order_law (left right : Term)
    (required : «direct_key_order_matches_singleton_arrays:requires/2» left right = .ok Term.true) :
    «direct_key_order_matches_singleton_arrays:ensures/2» left right = .ok Term.true := by
  unfold «direct_key_order_matches_singleton_arrays:requires/2» at required
  obtain ⟨a, b⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp required
  unfold «direct_key_order_matches_singleton_arrays:ensures/2»
  rw [direct_result left right a b]
  unfold «=</2»
  cases Term.compare (left.fuel right) left right <;> rfl

end Elixir.BeamJQ.IEEEPathOrderLawsTest
