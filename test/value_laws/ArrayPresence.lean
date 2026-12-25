module

public import Value
public import Elixir.BeamJQ.Number

@[expose] public section

namespace Elixir.BeamJQ.ValueLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Value
open Elixir.BeamJQ.Number
open Erlang.erlang

def flag (value : Bool) : Term := if value then Term.true else Term.false

def present (value : Bool) : Term := .tuple #[.atom "ok", flag value]

def truncatedFloat (value : Term.FiniteFloat) : Int :=
  value.toRat.num.tdiv value.toRat.den

abbrev indexWithinBounds (value : Term.FiniteFloat) : Prop :=
  -1 < value.toRat ∧ value.toRat < 2147483648

def array (items : List Term) : Term := .tuple #[.atom "array", Term.list items]
def number (value : Term) : Term := .tuple #[.atom "number", value]

theorem has_index_iff_below_length (items : List Term) (index : Nat) :
    «has_index?/2» (Term.list items) (.integer index) =
      .ok (flag (decide (index < items.length))) := by
  induction items generalizing index with
  | nil =>
    rw [«has_index?/2».eq_def]
    simp [flag]
  | cons first rest ih =>
    cases index with
    | zero => rw [«has_index?/2».eq_def]; rfl
    | succ index =>
      rw [«has_index?/2».eq_def]
      change («-/2» (.integer (index.succ : Int)) (.integer 1) >>= _) = _
      simp [«-/2_integers», Int.natCast_succ, ih]

theorem negative_fraction_truncates_to_zero (value : Term.FiniteFloat)
    (lower : -1 < value.toRat) (negative : ¬ 0 ≤ value.toRat.num) :
    truncatedFloat value = 0 := by
  have lowerNum : -(value.toRat.den : Int) < value.toRat.num := by
    simpa using (Rat.lt_iff (-1) value.toRat).mp lower
  have fraction : value.toRat.num.natAbs < value.toRat.den := by omega
  exact Int.tdiv_eq_zero_iff_natAbs_lt_or_eq_zero.mpr (Or.inl (by simpa using fraction))

theorem nonnegative_truncated_float (value : Term.FiniteFloat) (lower : -1 < value.toRat) :
    0 ≤ truncatedFloat value := by
  by_cases nonnegative : 0 ≤ value.toRat.num
  · exact Int.tdiv_nonneg nonnegative (Int.natCast_nonneg _)
  · rw [negative_fraction_truncates_to_zero value lower nonnegative]
    decide

theorem rat_order_flags (left right : Rat) :
    (Term.Compare.ratCompare left right).isLT = decide (left < right) ∧
      (Term.Compare.ratCompare left right).isGT = decide (right < left) := by
  by_cases less : left < right
  · have notGreater : ¬right < left := Rat.not_lt.mpr (Rat.le_of_lt less)
    simp [Term.Compare.ratCompare, compareOfLessAndEq, less, notGreater]
  · by_cases equal : left = right
    · subst right
      simp [Term.Compare.ratCompare, compareOfLessAndEq]
    · have greater : right < left :=
        Rat.lt_iff_le_and_ne.mpr ⟨Rat.not_lt.mp less, Ne.symm equal⟩
      simp [Term.Compare.ratCompare, compareOfLessAndEq, less, equal, greater]

private theorem lower_index_bound (value : Term.FiniteFloat) :
    «>/2» (.float value) (.integer (-1)) = .ok (flag (decide (-1 < value.toRat))) := by
  rw [«>/2», Term.compare_step]
  simp [Term.Compare.compareStep, (rat_order_flags value.toRat (-1)).2, flag]

private theorem upper_index_bound (value : Term.FiniteFloat) :
    «</2» (.float value) (.integer 2147483648) = .ok (flag (decide (value.toRat < 2147483648))) := by
  rw [«</2», Term.compare_step]
  simp [Term.Compare.compareStep, (rat_order_flags value.toRat 2147483648).1, flag]

def hasConvertedIndex (items value : Term) : Except Lynx.Exception Term :=
  Lynx.Except.guard
    (Lynx.Except.andAlso («is_number/1» value)
      (Lynx.Except.andAlso («>/2» value (.integer (-1))) («</2» value (.integer 2147483648))))
    (fun _ => do
      let index ← «trunc/1» value
      let answer ← «has_index?/2» items index
      pure (.tuple #[.atom "ok", answer]))
    (fun _ => .ok (present false))

private theorem has_wrapped_selector (items : List Term) (value : Term)
    (converted : «double/1» (number value) = .ok value) :
    «has/2» (array items) (number value) = hasConvertedIndex (Term.list items) value := by
  rw [array, «has/2»]
  unfold number at converted
  cases items <;> (conv => lhs; unfold «has/2» Term.list) <;>
    simp [number, converted, «is_list/1», «is_map/1», «is_number/1», «is_tuple/1»,
      «tuple_size/1», «element/2», «==/2», Term.true, Term.false] <;>
    rfl

theorem converted_float_presence (items : List Term) (key : Term.FiniteFloat) :
    hasConvertedIndex (Term.list items) (.float key) =
      .ok (present (decide (indexWithinBounds key ∧ truncatedFloat key < (items.length : Int)))) := by
  by_cases lower : -1 < key.toRat <;> by_cases upper : key.toRat < 2147483648
  · unfold hasConvertedIndex
    simp only [lower_index_bound, upper_index_bound, lower, upper, decide_true, flag]
    change («has_index?/2» (Term.list items) (.integer (truncatedFloat key)) >>= _) = _
    obtain ⟨index, isNat⟩ := Int.eq_ofNat_of_zero_le (nonnegative_truncated_float key lower)
    simp [isNat, has_index_iff_below_length, present, indexWithinBounds, lower, upper]
  all_goals
    simp [hasConvertedIndex, lower_index_bound, upper_index_bound, «is_number/1»,
      indexWithinBounds, flag, lower, upper, Term.true, Term.false]

theorem finite_array_presence (items : List Term) (key : Term.FiniteFloat) :
    «has/2» (array items) (number (.float key)) =
      .ok (present (decide (indexWithinBounds key ∧ truncatedFloat key < (items.length : Int)))) := by
  have converted : «double/1» (number (.float key)) = .ok (.float key) := by
    unfold «double/1» number
    rfl
  rw [has_wrapped_selector items _ converted]
  exact converted_float_presence items key

private theorem length_means_finite_list (items : Term) (count : Int)
    (counted : Erlang.erlang.«length/1» items = .ok (.integer count)) :
    ∃ values : List Term, items = Term.list values := by
  cases items <;> try (simp [Erlang.erlang.«length/1»] at counted; done)
  case nil => exact ⟨[], rfl⟩
  case cons first rest =>
    cases measured : Erlang.erlang.«length/1» rest with
    | error error => simp [Erlang.erlang.«length/1», measured] at counted
    | ok value =>
      cases value <;> simp [Erlang.erlang.«length/1», measured] at counted
      rename_i n
      obtain ⟨tail, rfl⟩ := length_means_finite_list rest n measured
      exact ⟨first :: tail, rfl⟩
termination_by sizeOf items

theorem finite_list_of_length_requirement (items : Term)
    (required : (Erlang.erlang.«length/1» items >>= «is_integer/1») = .ok Term.true) :
    ∃ values : List Term, items = Term.list values := by
  obtain ⟨result, measured, integer⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  cases result <;> simp [«is_integer/1», Term.true, Term.false] at integer
  exact length_means_finite_list _ _ measured

theorem array_presence_law (items index : Term)
    (required : «array_presence_checks_the_truncated_index:requires/2» items index = .ok Term.true) :
    «array_presence_checks_the_truncated_index:ensures/2» items index = .ok Term.true := by
  simp only [«array_presence_checks_the_truncated_index:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at required
  obtain ⟨finite, proper⟩ := required
  obtain ⟨values, rfl⟩ := finite_list_of_length_requirement items proper
  cases index <;> simp [«is_float/1», Term.true, Term.false] at finite
  rename_i value
  unfold «array_presence_checks_the_truncated_index:ensures/2»
  change («has/2» (array values) (number (.float value)) >>= _) = _
  rw [finite_array_presence]
  by_cases lower : -1 < value.toRat <;> by_cases upper : value.toRat < 2147483648 <;>
    simp [lower_index_bound, upper_index_bound, lower, upper, flag, present, indexWithinBounds,
      «trunc/1», truncatedFloat, «</2_integers», «=:=/2», Term.true, Term.false]

theorem nonfinite_array_presence_law (items : Term)
    (required : «array_presence_rejects_nonfinite_indices:requires/1» items = .ok Term.true) :
    «array_presence_rejects_nonfinite_indices:ensures/1» items = .ok Term.true := by
  obtain ⟨values, rfl⟩ := finite_list_of_length_requirement items required
  have nan := has_wrapped_selector values (.atom "nan") (by unfold «double/1» number; rfl)
  have positive := has_wrapped_selector values (.atom "positive_infinity") (by unfold «double/1» number; rfl)
  have negative := has_wrapped_selector values (.atom "negative_infinity") (by unfold «double/1» number; rfl)
  simp [«array_presence_rejects_nonfinite_indices:ensures/1», array, number] at nan positive negative ⊢
  simp [nan, positive, negative, hasConvertedIndex, present, flag, «is_number/1», «=:=/2», Term.true, Term.false]

end Elixir.BeamJQ.ValueLawsTest
