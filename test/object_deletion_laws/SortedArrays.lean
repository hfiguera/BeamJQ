module

public import Traversal

@[expose] public section

namespace Elixir.BeamJQ.ObjectDeletionLawsTest

open Lynx (Term Exception)
open Erlang.erlang
open Elixir.BeamJQ.Path
open Elixir.BeamJQ.ArrayDeletion

private def maxFloat (negative : Bool) : Term.FiniteFloat :=
  ⟨negative, 2046, 4503599627370495⟩

private theorem double_small (n : Int)
    (upper : Term.compare (Term.fuel (.integer n) (.float (maxFloat false)))
      (.integer n) (.float (maxFloat false)) ≠ .gt)
    (lower : Term.compare (Term.fuel (.integer n) (.float (maxFloat true)))
      (.integer n) (.float (maxFloat true)) ≠ .lt) :
    Elixir.BeamJQ.Number.«double/1» (.integer n) = «float/1» (.integer n) := by
  unfold Elixir.BeamJQ.Number.«double/1»
  simp only [maxFloat] at upper lower
  simp [Term.isMember, «>/2», «</2», Term.false, upper, lower]

private theorem converted_bits (n : Int) (bits : Nat)
    (encoded : (Float.Model.ofInt n).toBits.toNat = bits)
    (finite : bits / 2 ^ 52 % 2048 < 2047) :
    Term.FiniteFloat.ofInt n = some
      ⟨bits / 2 ^ 63 != 0, ⟨bits / 2 ^ 52 % 2048, finite⟩,
        ⟨bits % 2 ^ 52, Nat.mod_lt _ (by decide)⟩⟩ := by
  unfold Term.FiniteFloat.ofInt
  dsimp only
  split
  · simp only [encoded]
  · rename_i impossible
    exact (impossible (by simpa only [encoded] using finite)).elim

private theorem converted_zero : Term.FiniteFloat.ofInt 0 = some ⟨false, 0, 0⟩ :=
  converted_bits 0 0 (by decide +kernel) (by decide +kernel)

private theorem converted_one : Term.FiniteFloat.ofInt 1 = some ⟨false, 1023, 0⟩ :=
  converted_bits 1 4607182418800017408 (by decide +kernel) (by decide +kernel)

private theorem converted_negative : Term.FiniteFloat.ofInt (-1) = some ⟨true, 1023, 0⟩ :=
  converted_bits (-1) 13830554455654793216 (by decide +kernel) (by decide +kernel)

private theorem double_zero :
    Elixir.BeamJQ.Number.«double/1» (.integer 0) = .ok (.float ⟨false, 0, 0⟩) := by
  rw [double_small 0 (by rw [Term.compare_step]; decide +kernel) (by rw [Term.compare_step]; decide +kernel)]
  simp [«float/1», converted_zero]

private theorem double_one :
    Elixir.BeamJQ.Number.«double/1» (.integer 1) = .ok (.float ⟨false, 1023, 0⟩) := by
  rw [double_small 1 (by rw [Term.compare_step]; decide +kernel) (by rw [Term.compare_step]; decide +kernel)]
  simp [«float/1», converted_one]

private theorem double_negative :
    Elixir.BeamJQ.Number.«double/1» (.integer (-1)) = .ok (.float ⟨true, 1023, 0⟩) := by
  rw [double_small (-1) (by rw [Term.compare_step]; decide +kernel) (by rw [Term.compare_step]; decide +kernel)]
  simp [«float/1», converted_negative]

private theorem index_zero : «index/1» (.integer 0) = .ok (.integer 0) := by
  unfold «index/1»
  have lower : compare (0 : Int) (-2147483648) = .gt := by decide +kernel
  have upper : compare (0 : Int) 2147483647 = .lt := by decide +kernel
  simp [double_zero, «trunc/1», «min/2», «max/2», lower, upper]

private theorem index_one : «index/1» (.integer 1) = .ok (.integer 1) := by
  have truncate : «trunc/1» (.float ⟨false, 1023, 0⟩) = .ok (.integer 1) := by
    have value : (⟨false, 1023, 0⟩ : Term.FiniteFloat).toRat = 1 := by decide +kernel
    simp [«trunc/1», value]
  unfold «index/1»
  have lower : compare (1 : Int) (-2147483648) = .gt := by decide +kernel
  have upper : compare (1 : Int) 2147483647 = .lt := by decide +kernel
  simp [double_one, truncate, «min/2», «max/2», lower, upper]

private theorem index_negative : «index/1» (.integer (-1)) = .ok (.integer (-1)) := by
  have truncate : «trunc/1» (.float ⟨true, 1023, 0⟩) = .ok (.integer (-1)) := by
    have value : (⟨true, 1023, 0⟩ : Term.FiniteFloat).toRat = -1 := by decide +kernel
    simp [«trunc/1», value]
  unfold «index/1»
  have lower : compare (-1 : Int) (-2147483648) = .gt := by decide +kernel
  have upper : compare (-1 : Int) 2147483647 = .lt := by decide +kernel
  simp [double_negative, truncate, «min/2», «max/2», lower, upper]

def arrayList (values : List Term) : Term := array (Term.list values)

private theorem at_second (other value : Term) :
    «array_at_position/2» (Term.list [other, value]) (.integer 1) = .ok value := by
  conv => lhs; unfold «array_at_position/2»
  change «array_at_position/2» (Term.list [value]) (.integer 0) = .ok value
  unfold «array_at_position/2»
  rfl

private theorem access_last (other value : Term) :
    «access/2» (arrayList [other, value]) (.integer (-1)) = .ok (okValue value) := by
  conv => lhs; unfold «access/2» arrayList array
  unfold «access/2»
  simp only [index_negative]
  simp [«is_list/1», «is_number/1», «array_at/2», «normalize_index/2», «position/2»,
    «</2_integers», Term.true, Term.false, «length/1», «+/2_integers», okValue]
  rw [at_second]
  rfl

private theorem access_second (other value : Term) :
    «access/2» (arrayList [other, value]) (.integer 1) = .ok (okValue value) := by
  conv => lhs; unfold «access/2» arrayList array
  unfold «access/2»
  simp only [index_one]
  simp [«is_list/1», «is_number/1», «array_at/2», «</2_integers», Term.true, Term.false, okValue]
  rw [at_second]
  rfl

private theorem replace_inner (other old new : Term) :
    Elixir.List.«do_replace_at/3» (Term.list [other, old]) (.integer 1) new = .ok (Term.list [other, new]) := by
  conv => lhs; unfold Elixir.List.«do_replace_at/3»
  change (do
    let tail ← Elixir.List.«do_replace_at/3» (Term.list [old]) (.integer 0) new
    Except.ok (Term.cons other tail)) = .ok (Term.list [other, new])
  unfold Elixir.List.«do_replace_at/3»
  rfl

private theorem replace_last (other old new : Term) :
    «put/3» (arrayList [other, old]) (.integer (-1)) new = .ok (okValue (arrayList [other, new])) := by
  conv => lhs; unfold «put/3» arrayList array
  unfold «put/3» «put_index/3» «write_index/2»
  simp only [index_negative]
  have upper : compare (1 : Int) 536870911 = .lt := by decide +kernel
  simp [«normalize_index/2», «position/2», Elixir.List.«replace_at/3»,
    «</2_integers», «>/2», «length/1», «+/2_integers», Term.true, Term.false, arrayList, array, okValue,
    «is_map/1», «is_list/1», «is_number/1», «==/2», Term.equal_eq_decide, upper]
  simp [«=:=/2», «is_integer/1», Term.true, Term.false]
  rw [replace_inner]
  rfl

private theorem replace_second (other old new : Term) :
    «put/3» (arrayList [other, old]) (.integer 1) new = .ok (okValue (arrayList [other, new])) := by
  conv => lhs; unfold «put/3» arrayList array
  unfold «put/3» «put_index/3» «write_index/2»
  simp only [index_one]
  have upper : compare (1 : Int) 536870911 = .lt := by decide +kernel
  simp [«normalize_index/2», «position/2», Elixir.List.«replace_at/3»,
    «</2_integers», «>/2», «length/1», Term.true, Term.false, arrayList, array, okValue,
    «is_map/1», «is_list/1», «is_number/1», «==/2», Term.equal_eq_decide, upper]
  simp [«=:=/2», «is_integer/1», Term.true, Term.false]
  rw [replace_inner]
  rfl

private theorem remove_one_span (values : List Term) (key : Term) {first last : Int}
    (resolved : «deletion_span/3» key (Term.list values) (.integer values.length) =
      .ok (okValue (spanTerm first last))) :
    «delete_keys/2» (arrayList values) (Term.list [key]) =
      .ok (okValue (arrayList (survivors [(first, last)] 0 values))) := by
  have spans : «deletion_spans/2» (Term.list [key]) (Term.list values) =
      .ok (okValue (spanTerms [(first, last)])) := by
    unfold «deletion_spans/2»
    rw [length_list, Lynx.Except.ok_bind]
    rw [«deletion_spans/4»]
    simp only [resolved, okValue, Lynx.Except.ok_bind]
    unfold «deletion_spans/4»
    rfl
  conv => lhs; unfold «delete_keys/2» arrayList array
  unfold «delete_keys/2»
  have kept := discard_survivors values [(first, last)]
  cases values <;> simp [«is_list/1», spans, kept, okValue, arrayList, array]

private theorem terminal_walk (values : List Term) (key : Term) {first last : Int}
    (resolved : «deletion_span/3» key (Term.list values) (.integer values.length) =
      .ok (okValue (spanTerm first last))) :
    Walk (arrayList values) (Term.list [Term.list [key]])
      (arrayList (survivors [(first, last)] 0 values)) true := by
  have finished : Groups (arrayList values) .nil [key] false
      (arrayList (survivors [(first, last)] 0 values)) true := by
    have run := Groups.finish (changed := false) (keys := [key]) (remove_one_span values key resolved)
    simpa [arrayList, array, nilValue, Term.equal] using run
  exact .run (.defer .last finished)

private theorem position_zero (values : List Term) :
    «deletion_span/3» (.integer 0) (Term.list values) (.integer values.length) =
      .ok (okValue (spanTerm 0 1)) := by
  unfold «deletion_span/3»
  have noNegative : «</2» (.float ⟨false, 0, 0⟩) (.integer 0) = .ok Term.false := by
    unfold «</2»
    rw [Term.compare_step]
    rfl
  simp [«is_number/1», double_zero, noNegative, «trunc/1», «index_span/2», Term.true, Term.false, spanTerm, okValue]

private theorem position_one (values : List Term) :
    «deletion_span/3» (.integer 1) (Term.list values) (.integer values.length) =
      .ok (okValue (spanTerm 1 2)) := by
  unfold «deletion_span/3»
  have noNegative : «</2» (.float ⟨false, 1023, 0⟩) (.integer 0) = .ok Term.false := by
    have order : Term.compare (Term.fuel (.float ⟨false, 1023, 0⟩) (.integer 0))
        (.float ⟨false, 1023, 0⟩) (.integer 0) = .gt := by
      rw [Term.compare_step]
      decide +kernel
    simp [«</2», order]
  have truncate : «trunc/1» (.float ⟨false, 1023, 0⟩) = .ok (.integer 1) := by
    have value : (⟨false, 1023, 0⟩ : Term.FiniteFloat).toRat = 1 := by decide +kernel
    simp [«trunc/1», value]
  simp [«is_number/1», double_one, noNegative, truncate, «index_span/2», Term.true, Term.false, spanTerm, okValue]

private theorem survivors_past (values : List Term) (first last position : Int) (past : last ≤ position) :
    survivors [(first, last)] position values = values := by
  induction values generalizing position with
  | nil => rfl
  | cons value rest ih =>
    have missed : covered [(first, last)] position = false := by simp [covered, Int.not_lt.mpr past]
    simp [survivors, missed, ih (position + 1) (by omega)]

theorem sequential_alias_law (unrelated first second third suffix size : Term)
    (required : «sequential_nested_aliases:requires/6» unrelated first second third suffix size = .ok Term.true) :
    «sequential_nested_aliases:ensures/6» unrelated first second third suffix size = .ok Term.true := by
  unfold «sequential_nested_aliases:requires/6» at required
  obtain ⟨length, measured, _⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  obtain ⟨rest, rfl, _⟩ := length_witness suffix length measured
  let before := arrayList (first :: second :: third :: rest)
  let middle := arrayList (second :: third :: rest)
  let afterBoth := arrayList (second :: rest)
  have firstEdit : Walk before (Term.list [.cons (.integer 0) .nil]) middle true := by
    have run := terminal_walk (first :: second :: third :: rest) (.integer 0)
      (position_zero (first :: second :: third :: rest))
    change Walk before (Term.list [.cons (.integer 0) .nil]) (arrayList (survivors [(0, 1)] 0 (first :: second :: third :: rest))) true at run
    simpa [before, middle, survivors, covered, survivors_past rest 0 1 3 (by decide)] using run
  have secondEdit : Walk middle (Term.list [.cons (.integer 1) .nil]) afterBoth true := by
    have run := terminal_walk (second :: third :: rest) (.integer 1) (position_one (second :: third :: rest))
    simpa [middle, afterBoth, survivors, covered, survivors_past rest 1 2 2 (by decide)] using run
  have compareFirst : «same_deletion_group?/2» (.integer (-1)) (.integer 0) = .ok Term.false := by
    unfold «same_deletion_group?/2»; rfl
  have compareSecond : «same_deletion_group?/2» (.integer 0) (.integer 1) = .ok Term.false := by
    unfold «same_deletion_group?/2»; rfl
  have removeDeferred := remove_one_span [unrelated, afterBoth] (.integer 0) (position_zero [unrelated, afterBoth])
  have finish : Groups (arrayList [unrelated, afterBoth]) .nil [.integer 0] true (arrayList [afterBoth]) true := by
    have finished := Groups.finish (changed := true) (keys := [.integer 0]) removeDeferred
    simpa [survivors, covered] using finished
  have secondGroup := Groups.edit (changed := true) (path := .cons (.integer 1) .nil) (by simp) Prefix.last
    (Child.replace (access_second unrelated middle) (by simp [middle, arrayList, array, nilValue])
      secondEdit (replace_second unrelated middle afterBoth)) finish
  have terminal := Groups.defer (Prefix.stop compareSecond) secondGroup
  have both := Groups.edit (changed := false) (path := .cons (.integer 0) .nil)
    (by simp) (Prefix.stop compareFirst)
    (Child.replace (access_last unrelated before) (by simp [before, arrayList, array, nilValue])
      firstEdit (replace_last unrelated before middle)) terminal
  have result := replay_sorted
    (paths := [[.integer (-1), .integer 0], [.integer 0], [.integer 1, .integer 1]])
    (by simp) (Walk.run both)
  simp only [List.map_cons, List.map_nil] at result
  unfold «sequential_nested_aliases:ensures/6»
  change (do
    let actual ← «delete_sorted/2» (arrayList [unrelated, before])
      (Term.list [Term.list [.integer (-1), .integer 0], Term.list [.integer 0],
        Term.list [.integer 1, .integer 1]])
    «=:=/2» actual (success (arrayList [afterBoth]) true)) = .ok Term.true
  rw [result, Lynx.Except.ok_bind]
  simp [«=:=/2»]

def lowerFraction : Term := .float ⟨false, 1022, 0⟩
def upperFraction : Term := .float ⟨false, 1023, 2251799813685248⟩

def sliceKey (first last : Term) : Term :=
  match «slice_key/2» first last with
  | .ok key => key
  | .error _ => .nil

theorem slice_key_resolves (first last : Term) :
    «slice_key/2» first last = .ok (sliceKey first last) := by rfl

theorem float_identity (value : Term.FiniteFloat) :
    Elixir.BeamJQ.Number.«double/1» (.float value) = .ok (.float value) := by
  unfold Elixir.BeamJQ.Number.«double/1»
  rfl

-- Compare the start to the slot's right edge and the end to its left edge.
theorem fractional_span_slots (first last : Term.FiniteFloat) :
    ∃ start stop : Int,
      «slice_span/2» (.float first) (.float last) = .ok (spanTerm start stop) ∧
      ∀ slot : Int, (start ≤ slot ∧ slot < stop) ↔
        (first.toRat < ((slot + 1 : Int) : Rat) ∧ (slot : Rat) < last.toRat) := by
  refine ⟨first.toRat.floor, max first.toRat.floor last.toRat.ceil, ?_, ?_⟩
  · simp [«slice_span/2», «floor/1», «ceil/1», max_integer, spanTerm]
  · intro slot
    rw [← Rat.floor_lt_iff, ← Rat.lt_ceil_iff]
    omega

private theorem rat_lt (a b : Rat) :
    (Term.Compare.ratCompare a b).isLT = decide (a < b) := by
  unfold Term.Compare.ratCompare
  by_cases less : a < b <;> by_cases equal : a = b <;> simp [less, equal, compareOfLessAndEq]

private theorem float_lt_integer (first : Term.FiniteFloat) (slot : Int) :
    «</2» (.float first) (.integer slot) = .ok (flag (decide (first.toRat < (slot : Rat)))) := by
  rw [«</2», Term.compare_step]
  simp [Term.Compare.compareStep, rat_lt, flag]

private theorem integer_lt_float (slot : Int) (last : Term.FiniteFloat) :
    «</2» (.integer slot) (.float last) = .ok (flag (decide ((slot : Rat) < last.toRat))) := by
  rw [«</2», Term.compare_step]
  simp [Term.Compare.compareStep, rat_lt, flag]

private theorem window_survivors (items : List Term) (position start stop : Int) (first last : Term.FiniteFloat)
    (window : ∀ slot : Int, (start ≤ slot ∧ slot < stop) ↔
      (first.toRat < ((slot + 1 : Int) : Rat) ∧ (slot : Rat) < last.toRat)) :
    «fractional_survivors/4» (Term.list items) (.float first) (.float last) (.integer position) =
      .ok (Term.list (survivors [(start, stop)] position items)) := by
  induction items generalizing position with
  | nil => unfold «fractional_survivors/4» survivors; rfl
  | cons value rest ih =>
    conv => lhs; unfold «fractional_survivors/4»
    have selected : covered [(start, stop)] position =
        decide (first.toRat < ((position + 1 : Int) : Rat) ∧ (position : Rat) < last.toRat) := by
      change (decide (start ≤ position ∧ position < stop) || false) = _
      simp only [Bool.or_false]
      exact decide_eq_decide.mpr (window position)
    by_cases begins : first.toRat < (position : Rat) + 1 <;>
      by_cases ends : (position : Rat) < last.toRat <;>
      simp [«+/2_integers», ih, float_lt_integer, integer_lt_float, flag, begins, ends, survivors,
        selected, Term.true, Term.false]

theorem fractional_survivors_law (items first last size : Term)
    (required : «keeps_fractional_survivors:requires/4» items first last size = .ok Term.true) :
    «keeps_fractional_survivors:ensures/4» items first last size = .ok Term.true := by
  unfold «keeps_fractional_survivors:requires/4» at required
  obtain ⟨length, measured, valid⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  obtain ⟨checked, lastIs⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp valid
  obtain ⟨_, firstIs⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp checked
  obtain ⟨original, rfl, _⟩ := length_witness items length measured
  cases first <;> simp [«is_float/1», Term.true] at firstIs
  cases last <;> simp [«is_float/1», Term.true] at lastIs
  rename_i first last
  obtain ⟨start, stop, rounded, window⟩ := fractional_span_slots first last
  unfold «keeps_fractional_survivors:ensures/4»
  simp only [rounded, Lynx.Except.ok_bind]
  change (do
    let actual ← «discard/2» (Term.list original) (spanTerms [(start, stop)])
    let expected ← «fractional_survivors/4» (Term.list original) (.float first) (.float last) (.integer 0)
    «=:=/2» actual expected) = .ok Term.true
  simp [discard_survivors, window_survivors original 0 start stop first last window, «=:=/2»]

theorem in_bounds_float (raw : Term.FiniteFloat) (size : Int) (default : Term)
    (above : Term.compare (Term.fuel (.float raw) (.integer 0)) (.float raw) (.integer 0) = .gt)
    (below : (Term.compare (Term.fuel (.float raw) (.integer size)) (.float raw) (.integer size)).isLE = true) :
    «slice_bound/3» (.float raw) (.integer size) default = .ok (okValue (.float raw)) := by
  unfold «slice_bound/3»
  simp [float_identity, «is_number/1», Term.true, Term.false, «clip_bound/2», «position/2», «</2»,
    «min/2», «max/2», above, below, okValue]

theorem resolves_fractional_range {first last : Term}
    (lowerBound : «slice_bound/3» first (.integer 3) (.integer 0) = .ok (okValue lowerFraction))
    (upperBound : «slice_bound/3» last (.integer 3) (.integer 3) = .ok (okValue upperFraction)) :
    «slice_range/2» (.integer 3) (sliceKey first last) = .ok (.tuple #[.atom "ok", .integer 0, .integer 2]) := by
  let endKey := Term.bitstring ⟨#[101, 110, 100]⟩ 0 (by decide)
  let startKey := Term.bitstring ⟨#[115, 116, 97, 114, 116]⟩ 0 (by decide)
  have ready : ∃ fields, Elixir.BeamJQ.Object.«fields/1» (sliceKey first last) = .ok fields ∧
      Term.getMapKeys [endKey, startKey] fields = [last, first] := by
    exact ⟨_, rfl, rfl⟩
  obtain ⟨fields, read, bounds⟩ := ready
  unfold «slice_range/2»
  simp only [read, Lynx.Except.ok_bind, endKey, startKey, bounds, lowerBound, upperBound, okValue]
  have firstRat : (⟨false, 1022, 0⟩ : Term.FiniteFloat).toRat.floor = 0 := by decide +kernel
  have lastRat : (⟨false, 1023, 2251799813685248⟩ : Term.FiniteFloat).toRat.ceil = 2 := by decide +kernel
  have proper : compare (0 : Int) 2 = .lt := by decide +kernel
  simp [«slice_span/2», lowerFraction, upperFraction, «floor/1», «ceil/1», «max/2», firstRat, lastRat, proper]

private theorem fractional_key_map (first last : Term) : ∃ entries, sliceKey first last = .map entries :=
  ⟨_, rfl⟩

private theorem read_fractional (first second third start stop : Term)
    (resolved : «slice_range/2» (.integer 3) (sliceKey start stop) =
      .ok (.tuple #[.atom "ok", .integer 0, .integer 2])) :
    «access/2» (arrayList [first, second, third]) (sliceKey start stop) =
      .ok (okValue (arrayList [first, second])) := by
  obtain ⟨entries, shape⟩ := fractional_key_map start stop
  rw [shape] at resolved ⊢
  conv => lhs; unfold «access/2» arrayList array
  unfold «access/2»
  simp [resolved, «slice/3», «-/2», «length/1», arrayList, array, okValue]
  rfl

private theorem write_fractional (first second third start stop : Term)
    (resolved : «slice_range/2» (.integer 3) (sliceKey start stop) =
      .ok (.tuple #[.atom "ok", .integer 0, .integer 2])) :
    «put/3» (arrayList [first, second, third]) (sliceKey start stop) (arrayList [first]) =
      .ok (okValue (arrayList [first, third])) := by
  obtain ⟨entries, shape⟩ := fractional_key_map start stop
  rw [shape] at resolved ⊢
  conv => lhs; unfold «put/3» arrayList array
  unfold «put/3»
  simp [resolved, «splice/4», «length/1», «items/1», arrayList, array, okValue]
  rfl

theorem delete_resolved_fractional (first second third start stop : Term)
    (resolved : «slice_range/2» (.integer 3) (sliceKey start stop) =
      .ok (.tuple #[.atom "ok", .integer 0, .integer 2])) :
    «delete_sorted/2» (arrayList [first, second, third]) (Term.list [Term.list [sliceKey start stop, .integer 1]]) =
      .ok (success (arrayList [first, third]) true) := by
  have inner : Walk (arrayList [first, second]) (Term.list [Term.list [.integer 1]]) (arrayList [first]) true := by
    have run := terminal_walk [first, second] (.integer 1) (position_one [first, second])
    simpa [survivors, covered] using run
  have finish : Groups (arrayList [first, third]) .nil [] true (arrayList [first, third]) true := by
    exact Groups.finish (keys := []) (changed := true) (by unfold «delete_keys/2»; rfl)
  have group := Groups.edit (changed := false) (path := .cons (.integer 1) .nil) (by simp) Prefix.last
    (Child.replace (read_fractional first second third start stop resolved) (by simp [arrayList, array, nilValue])
      inner (write_fractional first second third start stop resolved)) finish
  exact replay_sorted (paths := [[sliceKey start stop, .integer 1]]) (by simp) (Walk.run group)

theorem fractional_slice_law (first second third : Term) :
    «fractional_slice_traversal:ensures/3» first second third = .ok Term.true := by
  have lowerBound : «slice_bound/3» lowerFraction (.integer 3) (.integer 0) =
      .ok (okValue lowerFraction) := by
    apply in_bounds_float
    · rw [Term.compare_step]; decide +kernel
    · rw [Term.compare_step]; decide +kernel
  have upperBound : «slice_bound/3» upperFraction (.integer 3) (.integer 3) =
      .ok (okValue upperFraction) := by
    apply in_bounds_float
    · rw [Term.compare_step]; decide +kernel
    · rw [Term.compare_step]; decide +kernel
  have applied := delete_resolved_fractional first second third lowerFraction upperFraction
    (resolves_fractional_range lowerBound upperBound)
  unfold «fractional_slice_traversal:ensures/3»
  change (do
    let key ← «slice_key/2» lowerFraction upperFraction
    let actual ← «delete_sorted/2» (arrayList [first, second, third]) (Term.list [Term.list [key, .integer 1]])
    «=:=/2» actual (success (arrayList [first, third]) true)) = .ok Term.true
  rw [slice_key_resolves lowerFraction upperFraction, Lynx.Except.ok_bind, applied, Lynx.Except.ok_bind]
  simp [«=:=/2»]

end Elixir.BeamJQ.ObjectDeletionLawsTest
