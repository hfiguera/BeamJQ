module

public import Bounds

@[expose] public section

namespace Elixir.BeamJQ.Verification.N05LawsTest

open Lynx (Term)
open Elixir.BeamJQ.Path Elixir.BeamJQ.ArrayDeletion Erlang.erlang

private inductive NumericBound where
  | integral (value : Int)
  | fractional (value : Term.FiniteFloat)

private def NumericBound.encode : NumericBound → Term
  | .integral value => .integer value
  | .fractional value => .float value

private def NumericBound.rational : NumericBound → Rat
  | .integral value => value
  | .fractional value => value.toRat

-- jq shifts a negative endpoint in binary64 before applying the clip.
def relativeFloat (size : Int) (value : Term.FiniteFloat) : Option Term.FiniteFloat :=
  if value.toRat < 0 then Term.FiniteFloat.ofInt size >>= (·.add value)
  else some value

private def clippedFloat (size : Int) (value : Term.FiniteFloat) : NumericBound :=
  if value.toRat < 0 then .integral 0
  else if (size : Rat) < value.toRat then .integral size
  else .fractional value

def clipRat (size : Int) (value : Rat) : Rat :=
  if value < 0 then 0 else if (size : Rat) < value then (size : Rat) else value

private theorem clipped_rational (size : Int) (value : Term.FiniteFloat) :
    (clippedFloat size value).rational = clipRat size value.toRat := by
  unfold clippedFloat clipRat
  split
  · rfl
  · split <;> rfl

private theorem compare_float_integer (value : Term.FiniteFloat) (bound : Int) :
    Term.compare ((Term.float value).fuel (.integer bound)) (.float value) (.integer bound) =
      compareOfLessAndEq value.toRat (bound : Rat) := by
  rw [Term.compare_step]
  rfl

private theorem less_than_zero (value : Term.FiniteFloat) :
    «</2» (.float value) (.integer 0) = .ok (if value.toRat < 0 then Term.true else Term.false) := by
  rw [«</2», compare_float_integer]
  by_cases less : value.toRat < 0 <;> by_cases equal : value.toRat = 0 <;>
    simp [compareOfLessAndEq, less, equal]

private theorem position_matches_binary64 (value : Term.FiniteFloat) (size : Int) :
    «position/2» (.float value) (.integer size) =
      match relativeFloat size value with
      | some shifted => .ok (.float shifted)
      | none => .error (.error (.atom "badarith")) := by
  unfold «position/2» relativeFloat
  by_cases less : value.toRat < 0 <;>
    simp [less_than_zero, less, Term.true, Term.false] <;> rfl

private theorem clip_relative_position (size : Int) (value : Term.FiniteFloat) (nonnegative : 0 ≤ size) :
    (do
      let lower ← «max/2» (.float value) (.integer 0)
      «min/2» lower (.integer size)) = .ok (clippedFloat size value).encode := by
  have low :
      «max/2» (.float value) (.integer 0) =
        .ok (if value.toRat < 0 then .integer 0 else .float value) := by
    rw [«max/2», compare_float_integer]
    by_cases negative : value.toRat < 0 <;> by_cases zero : value.toRat = 0 <;>
      simp [compareOfLessAndEq, negative, zero]
  have high :
      «min/2» (.float value) (.integer size) =
        .ok (if (size : Rat) < value.toRat then .integer size else .float value) := by
    rw [«min/2», compare_float_integer]
    by_cases below : value.toRat < (size : Rat)
    · have notAbove := Rat.not_lt.mpr (Rat.le_of_lt below)
      simp [compareOfLessAndEq, below, notAbove]
    · by_cases equal : value.toRat = (size : Rat)
      · simp [compareOfLessAndEq, equal]
      · have above := Rat.lt_of_le_of_ne (Rat.not_lt.mp below) (Ne.symm equal)
        simp [compareOfLessAndEq, below, equal, above]
  rw [low, Lynx.Except.ok_bind]
  by_cases negative : value.toRat < 0
  · simp [clippedFloat, negative, NumericBound.encode, «min/2», Int.isLE_compare, nonnegative]
  · simp [clippedFloat, negative, high]
    split <;> rfl

private theorem finite_bound (size : Int) (value shifted : Term.FiniteFloat) (default : Term)
    (nonnegative : 0 ≤ size) (position : relativeFloat size value = some shifted) :
    «slice_bound/3» (wrapped (.float value)) (.integer size) default =
      .ok (boundResult (clippedFloat size shifted).encode) := by
  have clip : «clip_bound/2» (.float value) (.integer size) =
      .ok (clippedFloat size shifted).encode := by
    unfold «clip_bound/2»
    rw [position_matches_binary64, position, Lynx.Except.ok_bind]
    exact clip_relative_position size shifted nonnegative
  simp [wrapped, boundResult, «slice_bound/3», Elixir.BeamJQ.Number.«double/1».eq_def,
    «is_number/1», «is_tuple/1», «element/2», «tuple_size/1», «==/2»,
    Lynx.Except.orElse, Lynx.Except.andAlso, Term.true, Term.false, clip]

private theorem numeric_span (low high : NumericBound) :
    «slice_span/2» low.encode high.encode = .ok
      (.tuple #[.integer low.rational.floor, .integer (max low.rational.floor high.rational.ceil)]) := by
  cases low <;> cases high <;>
    simp [«slice_span/2», «floor/1», «ceil/1», NumericBound.encode, NumericBound.rational, max_int]

def startSlot (size : Int) (start : Term.FiniteFloat) : Int := (clipRat size start.toRat).floor

def stopSlot (size : Int) (start stop : Term.FiniteFloat) : Int :=
  max (startSlot size start) (clipRat size stop.toRat).ceil

theorem finite_range (size : Int) (first last shiftedFirst shiftedLast : Term.FiniteFloat)
    (nonnegative : 0 ≤ size)
    (firstPosition : relativeFloat size first = some shiftedFirst)
    (lastPosition : relativeFloat size last = some shiftedLast) :
    «slice_range/2» (.integer size) (sliceKey (wrapped (.float first)) (wrapped (.float last))) =
      .ok (rangeResult (startSlot size shiftedFirst) (stopSlot size shiftedFirst shiftedLast)) := by
  have span := numeric_span (clippedFloat size shiftedFirst) (clippedFloat size shiftedLast)
  rw [clipped_rational, clipped_rational] at span
  exact resolves_range _ _ _ _ _ _ _
    (finite_bound _ _ _ _ nonnegative firstPosition) (finite_bound _ _ _ _ nonnegative lastPosition) span

theorem normalized_slots_in_bounds (size : Int) (first last : Term.FiniteFloat) (nonnegative : 0 ≤ size) :
    0 ≤ startSlot size first ∧ startSlot size first ≤ stopSlot size first last ∧
      stopSlot size first last ≤ size := by
  have sizeRat : (0 : Rat) ≤ (size : Rat) := by exact_mod_cast nonnegative
  have clipped (value : Rat) : 0 ≤ clipRat size value ∧ clipRat size value ≤ (size : Rat) := by
    unfold clipRat
    split
    · exact ⟨Rat.le_refl, sizeRat⟩
    · rename_i notNegative
      split
      · exact ⟨sizeRat, Rat.le_refl⟩
      · rename_i notAbove
        exact ⟨Rat.not_lt.mp notNegative, Rat.not_lt.mp notAbove⟩
  have firstLower : 0 ≤ (clipRat size first.toRat).floor :=
    Rat.le_floor_iff.mpr (clipped _).1
  have firstUpper : (clipRat size first.toRat).floor ≤ size := by
    simpa using Rat.floor_monotone (clipped first.toRat).2
  have lastUpper : (clipRat size last.toRat).ceil ≤ size := Rat.ceil_le_iff.mpr (clipped _).2
  exact ⟨firstLower, Int.le_max_left _ _, Int.max_le.mpr ⟨firstUpper, lastUpper⟩⟩

private theorem observed_position (value : Term.FiniteFloat) (size : Int)
    (observed : («position/2» (.float value) (.integer size) >>= «is_float/1») = .ok Term.true) :
    ∃ shifted, relativeFloat size value = some shifted := by
  rw [position_matches_binary64] at observed
  cases result : relativeFloat size value with
  | none => simp [result] at observed
  | some shifted => exact ⟨shifted, rfl⟩

private theorem finite_float (value : Term) (test : «is_float/1» value = .ok Term.true) :
    ∃ float : Term.FiniteFloat, value = .float float := by
  cases value <;> simp [«is_float/1», Term.true, Term.false] at test
  exact ⟨_, rfl⟩

theorem finite_span_law (first last size : Term)
    (required : «finite_endpoints_normalize_to_a_bounded_span:requires/3» first last size =
      .ok Term.true) :
    «finite_endpoints_normalize_to_a_bounded_span:ensures/3» first last size = .ok Term.true := by
  unfold «finite_endpoints_normalize_to_a_bounded_span:requires/3» at required
  obtain ⟨checked, shiftedLast⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp required
  obtain ⟨checked, shiftedFirst⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp checked
  obtain ⟨checked, sizeNonnegative⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp checked
  obtain ⟨checked, sizeInt⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp checked
  obtain ⟨firstFloat, lastFloat⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp checked
  obtain ⟨first, rfl⟩ := finite_float first firstFloat
  obtain ⟨last, rfl⟩ := finite_float last lastFloat
  obtain ⟨size, rfl, nonnegative⟩ := nonnegative_integer size sizeInt sizeNonnegative
  obtain ⟨left, positionLeft⟩ := observed_position first size shiftedFirst
  obtain ⟨right, positionRight⟩ := observed_position last size shiftedLast
  have span := finite_range size first last left right nonnegative positionLeft positionRight
  obtain ⟨lower, ordered, upper⟩ := normalized_slots_in_bounds size left right nonnegative
  have keys :
      «slice_key/2» (.tuple #[.atom "number", .float first]) (.tuple #[.atom "number", .float last]) =
        .ok (sliceKey (wrapped (.float first)) (wrapped (.float last))) :=
    slice_key_resolves _ _
  unfold «finite_endpoints_normalize_to_a_bounded_span:ensures/3»
  rw [keys, Lynx.Except.ok_bind, span, Lynx.Except.ok_bind]
  simp [rangeResult, «>=/2_integers», lower, ordered, upper, Lynx.Except.andAlso, Term.true]

end Elixir.BeamJQ.Verification.N05LawsTest
