module

public import NestedComparison
public import SearchModel

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Term)
open Elixir.BeamJQ.ArraySearchLawsTest
open Elixir.BeamJQ.Evaluator.ArraySearch
open Elixir.BeamJQ.ObjectDeletionLawsTest (orderTerm)
open Erlang.erlang

theorem search_sorted_bounded (depth : Nat) (model : NumericOrder Numeric)
    (keys : Array (ArrayScalar Numeric)) (target : ArrayScalar Numeric) (rank : Int → Int) (targetRank : Int)
    (sorted : ∀ i j : Int, 0 ≤ i → i ≤ j → j < (keys.size : Int) → rank i ≤ rank j)
    (ranked : ∀ (i : Int) (nonnegative : 0 ≤ i) (inside : i < (keys.size : Int)),
      comparisonTerm (referenceCompare model.compare target (getElem keys i.toNat (by omega)) 0) =
        comparison targetRank (rank i)) :
    ∃ answer : SearchAnswer,
      «search/3» (comparisonDispatch depth) (.tuple (keys.map (ArrayScalar.encode model.encode)))
        (target.encode model.encode) comparisonCallback = .ok answer.encode ∧
        answer.valid rank targetRank keys.size := by
  let entries := keys.map (ArrayScalar.encode model.encode)
  have size : entries.size = keys.size := Array.size_map
  have consistent (i : Int) (nonnegative : 0 ≤ i) (inside : i < (entries.size : Int)) :
      probe (comparisonDispatch depth) (.tuple entries) (target.encode model.encode) comparisonCallback i =
        .ok (comparison targetRank (rank i)) := by
    have keyInside : i.toNat < keys.size := by omega
    have index : (i + 1).toNat - 1 = i.toNat := by omega
    have positive : 1 ≤ i + 1 := by omega
    have lookup : «element/2» (.integer (i + 1)) (.tuple entries) =
        .ok (keys[i.toNat].encode model.encode) := by
      simp [«element/2», index, positive, entries, keyInside]
    unfold probe
    rw [lookup, Lynx.Except.ok_bind, callback_matches]
    exact congrArg Except.ok (ranked i nonnegative (by omega))
  have result := search_sorted_tuple (comparisonDispatch depth) entries (target.encode model.encode)
    comparisonCallback rank targetRank (fun i j nonnegative before inside => sorted i j nonnegative before (by omega))
    consistent
  simpa only [size] using result

private theorem integer_order_rank (left right : Int) :
    comparisonTerm (some (integerOrder.compare left right)) = comparison left right := by
  by_cases less : left < right
  · simp [integerOrder, Int.compare_eq_lt.mpr less, comparisonTerm, orderTerm, comparison, less]
  · by_cases greater : right < left
    · simp [integerOrder, Int.compare_eq_gt.mpr greater, comparisonTerm, orderTerm, comparison, less, greater]
    · have equal : left = right := by omega
      subst right
      simp [integerOrder, comparisonTerm, orderTerm, comparison]

private theorem single_integer_search (depth : Nat) (value target : Int) :
    «search/3» (comparisonDispatch depth) (.tuple #[.integer value]) (.integer target) comparisonCallback =
      .ok (numbered (if target < value then -1 else if value < target then -2 else 0)) := by
  let keys : Array (ArrayScalar Int) := #[.number value]
  have ranked (i : Int) (nonnegative : 0 ≤ i) (inside : i < (keys.size : Int)) :
      comparisonTerm (referenceCompare integerOrder.compare (.number target) (getElem keys i.toNat (by omega)) 0) =
        comparison target value := by
    change i < 1 at inside
    have zero : i = 0 := by omega
    subst i
    exact integer_order_rank target value
  obtain ⟨answer, runs, valid⟩ := search_sorted_bounded depth integerOrder keys (.number target)
    (fun _ => value) target (fun _ _ _ _ _ => Int.le_refl _) ranked
  simp only [keys, Array.map_singleton, ArrayScalar.encode, integerOrder] at runs
  rw [runs]
  congr 1
  cases answer with
  | found index =>
    change 0 ≤ index ∧ index < 1 ∧ value = target at valid
    obtain ⟨nonnegative, inside, rfl⟩ := valid
    have zero : index = 0 := by omega
    simp [SearchAnswer.encode, zero]
  | insertion index =>
    change 0 ≤ index ∧ index ≤ 1 ∧ (∀ i, 0 ≤ i → i < index → value < target) ∧
      (∀ i, index ≤ i → i < 1 → target < value) at valid
    obtain ⟨nonnegative, inside, below, above⟩ := valid
    rcases (show index = 0 ∨ index = 1 by omega) with rfl | rfl
    · simp [SearchAnswer.encode, above 0 (by omega) (by omega)]
    · have greater := below 0 (by omega) (by omega)
      simp [SearchAnswer.encode, greater, Int.not_lt.mpr (Int.le_of_lt greater)]

theorem production_search_single_integer_law (depth : Nat) (value target : Term)
    (requires : «production_searches_single_integer:requires/2» value target = .ok Term.true) :
    Lynx.apply «production_searches_single_integer:ensures/2» Erlang.program.fun_table depth value target =
      .ok Term.true := by
  simp only [«production_searches_single_integer:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at requires
  obtain ⟨valueInteger, targetInteger⟩ := requires
  cases value <;> simp [«is_integer/1», Term.true, Term.false] at valueInteger
  cases target <;> simp [«is_integer/1», Term.true, Term.false] at targetInteger
  rename_i value target
  unfold Lynx.apply «production_searches_single_integer:ensures/2»
  change («search/3» (comparisonDispatch depth) (.tuple #[.integer value]) (.integer target) comparisonCallback
    >>= _) = _
  rw [single_integer_search, Lynx.Except.ok_bind]
  by_cases less : target < value <;> by_cases greater : value < target <;>
    simp [«</2_integers», less, greater, numbered, «=:=/2», Term.true, Term.false]

end Elixir.BeamJQ.IEEEPathOrderLawsTest
