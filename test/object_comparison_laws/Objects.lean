module

public import Elixir.BeamJQ.ObjectComparisonLawsTest
public import Elixir.BeamJQ.Comparison

@[expose] public section

namespace Elixir.BeamJQ.ObjectComparisonLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Comparison
open Erlang.erlang

def eqOrder : Term := .atom "eq"
def orderMode : Term := .atom "ordering"

inductive FieldScan (left right depth mode : Term) : List Term → Term → Prop
  | empty : FieldScan left right depth mode [] eqOrder
  | equal {key lhs rhs rest result}
      (leftValue : «map_get/2» key left = .ok lhs)
      (rightValue : «map_get/2» key right = .ok rhs)
      (compareValue : «compare/4» lhs rhs depth mode = .ok eqOrder)
      (later : FieldScan left right depth mode rest result) :
      FieldScan left right depth mode (key :: rest) result
  | decisive {key lhs rhs rest result}
      (leftValue : «map_get/2» key left = .ok lhs)
      (rightValue : «map_get/2» key right = .ok rhs)
      (compareValue : «compare/4» lhs rhs depth mode = .ok result)
      (differs : result ≠ eqOrder) :
      FieldScan left right depth mode (key :: rest) result

theorem fields_use_first_decisive_comparison {left right depth mode keys result}
    (scan : FieldScan left right depth mode keys result) :
    «compare_fields/5» (.list keys) left right depth mode = .ok result := by
  induction scan with
  | empty => rw [«compare_fields/5».eq_def]; rfl
  | equal readLeft readRight compared _ later =>
    rw [«compare_fields/5».eq_def]
    simp only [readLeft, readRight, compared, eqOrder, Lynx.Except.ok_bind]
    exact later
  | decisive readLeft readRight compared differs =>
    rw [«compare_fields/5».eq_def]
    simp only [readLeft, readRight, compared, Lynx.Except.ok_bind]
    split
    · exact (differs rfl).elim
    · rfl

theorem object_members_skip_values_when_keys_differ {leftKeys rightKeys left right depth mode result : Term}
    (compared : «compare_object_keys/4» leftKeys rightKeys depth mode = .ok result)
    (differs : result ≠ eqOrder) :
    «compare_object_members/6» leftKeys rightKeys left right depth mode = .ok result := by
  rw [«compare_object_members/6».eq_def, compared, Lynx.Except.ok_bind]
  split
  · exact (differs rfl).elim
  · rfl

theorem object_members_compare_values_when_keys_match {keys : List Term}
    {left right depth mode result : Term}
    (keyOrder : «compare_object_keys/4» (.list keys) (.list keys) depth mode = .ok eqOrder)
    (scan : FieldScan left right depth mode keys result) :
    «compare_object_members/6» (.list keys) (.list keys) left right depth mode = .ok result := by
  rw [«compare_object_members/6».eq_def, keyOrder, Lynx.Except.ok_bind]
  exact fields_use_first_decisive_comparison scan

def aKey : Term := .bitstring ⟨#[97]⟩ 0 (Term.Bitstring.valid_aligned _)
def eKey : Term := .bitstring ⟨#[195, 169]⟩ 0 (Term.Bitstring.valid_aligned _)
def oneField (key value : Term) : Term := .map [(key, value)]
def orderedOneField (key value : Term) : Term :=
  .map [
    (.atom "reverse_keys", .list [key]),
    (.atom "fields", oneField key value),
    (.atom "__struct__", .atom "Elixir.BeamJQ.Object")
  ]

private theorem one_field_keys (key value : Term) :
    Erlang.maps.«keys/1» (oneField key value) = .ok (.list [key]) := by
  simp [oneField, Erlang.maps.«keys/1»]

private theorem sort_single_key (key : Term) :
    Elixir.Enum.«sort/1» (.list [key]) = .ok (.list [key]) := by
  unfold Elixir.Enum.«sort/1»
  change Erlang.lists.«sort/1» (.list [key]) = _
  unfold Erlang.lists.«sort/1»
  rfl

private theorem comparison_dispatch (left right : Term) (rank depth : Int)
    (rankLeft : «rank/1» left = .ok (.integer rank))
    (rankRight : «rank/1» right = .ok (.integer rank)) (fits : ¬10000 < depth) :
    «compare/4» left right (.integer depth) orderMode =
      «same_type/5» (.integer rank) left right (.integer depth) orderMode := by
  rw [«compare/4».eq_def]
  have differentMode : «/=/2» orderMode (.atom "unbounded") = .ok Term.true := rfl
  simp [differentMode, «>/2_integers», fits, rankLeft, rankRight, Term.true, Term.false]

def binaryKey (bytes : ByteArray) : Term :=
  .bitstring bytes 0 (Term.Bitstring.valid_aligned bytes)

def binaryKeyOrder (left right : ByteArray) : Ordering :=
  Term.compare ((binaryKey left).fuel (binaryKey right)) (binaryKey left) (binaryKey right)

def orderAtom : Ordering → Term
  | .lt => .atom "lt"
  | .eq => eqOrder
  | .gt => .atom "gt"

def keyListOrder : List ByteArray → List ByteArray → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | key :: left, other :: right =>
    match binaryKeyOrder key other with
    | .eq => keyListOrder left right
    | result => result

private theorem binary_key_compare (left right : ByteArray) (depth : Int) (fits : ¬10000 < depth) :
    «compare/4» (binaryKey left) (binaryKey right) (.integer depth) orderMode =
      .ok (orderAtom (binaryKeyOrder left right)) := by
  rw [comparison_dispatch _ _ 4 _ (by rfl) (by rfl) fits, «same_type/5».eq_def]
  change «order/2» (binaryKey left) (binaryKey right) = _
  unfold «order/2»
  by_cases equal : left = right
  · subst right
    have self : binaryKeyOrder left left = .eq := (Term.binary_compare_eq _ _).mpr rfl
    simp [«=:=/2», self, orderAtom, eqOrder]
  · have unequal : Term.compareExact ((binaryKey right).fuel (binaryKey left)) (binaryKey right)
        (binaryKey left) ≠ .eq := fun eq => Ne.symm equal ((Term.binary_compareExact_eq _ _).mp eq)
    have checked : «</2» (binaryKey left) (binaryKey right) =
        .ok (if (binaryKeyOrder left right).isLT then Term.true else Term.false) := rfl
    cases order : binaryKeyOrder left right with
    | eq => exact (equal ((Term.binary_compare_eq _ _).mp order)).elim
    | lt | gt => simp [«=:=/2», unequal, checked, order, Term.true, Term.false, orderAtom]

private theorem key_array_compare (left right : List ByteArray) (depth : Int) (fits : ¬10000 < depth) :
    «compare_arrays/4» (.list (left.map binaryKey)) (.list (right.map binaryKey)) (.integer depth) orderMode =
      .ok (orderAtom (keyListOrder left right)) := by
  induction left generalizing right with
  | nil => cases right <;> rw [«compare_arrays/4».eq_def] <;> rfl
  | cons first rest ih =>
    cases right with
    | nil => rw [«compare_arrays/4».eq_def]; rfl
    | cons other tail =>
      rw [«compare_arrays/4».eq_def]
      change («compare/4» (binaryKey first) (binaryKey other) (.integer depth) orderMode >>= _) = _
      rw [binary_key_compare _ _ _ fits, Lynx.Except.ok_bind]
      unfold keyListOrder
      cases result : binaryKeyOrder first other <;> first | rfl | exact ih tail

theorem object_key_lists_compare_lexicographically (left right : List ByteArray) (depth : Int)
    (fits : depth < 10000) :
    «compare_object_keys/4» (.list (left.map binaryKey)) (.list (right.map binaryKey)) (.integer depth) orderMode =
      .ok (orderAtom (keyListOrder left right)) := by
  rw [«compare_object_keys/4».eq_def]
  change «compare/4» (.list (left.map binaryKey)) (.list (right.map binaryKey)) (.integer depth) orderMode = _
  have listRank (keys : List ByteArray) : «rank/1» (.list (keys.map binaryKey)) = .ok (.integer 5) := by
    cases keys <;> rfl
  rw [comparison_dispatch _ _ 5 _ (listRank left) (listRank right) (by omega), «same_type/5».eq_def]
  change («shared_container?/3» (.list (left.map binaryKey)) (.list (right.map binaryKey)) orderMode >>= _) = _
  have separate : «shared_container?/3» (.list (left.map binaryKey)) (.list (right.map binaryKey))
      orderMode = .ok Term.false := rfl
  have items (keys : List ByteArray) :
      «items/1» (.list (keys.map binaryKey)) = .ok (.list (keys.map binaryKey)) := by
    cases keys <;> rfl
  rw [separate, Lynx.Except.ok_bind]
  change («items/1» (.list (left.map binaryKey)) >>= _) = _
  rw [items, Lynx.Except.ok_bind, items, Lynx.Except.ok_bind]
  have afterDepth : «+/2» (.integer depth) (.integer 1) = .ok (.integer (depth + 1)) := rfl
  change («+/2» (.integer depth) (.integer 1) >>= _) = _
  rw [afterDepth, Lynx.Except.ok_bind]
  exact key_array_compare left right (depth + 1) (by omega)

theorem compares_objects_after_sorting (left right leftFields rightFields leftKeys rightKeys
    sortedLeft sortedRight : Term) (depth : Int) (fits : ¬10000 < depth)
    (leftRank : «rank/1» left = .ok (.integer 6))
    (rightRank : «rank/1» right = .ok (.integer 6))
    (actualLeft : Elixir.BeamJQ.Object.«fields/1» left = .ok leftFields)
    (actualRight : Elixir.BeamJQ.Object.«fields/1» right = .ok rightFields)
    (keysLeft : Erlang.maps.«keys/1» leftFields = .ok leftKeys)
    (keysRight : Erlang.maps.«keys/1» rightFields = .ok rightKeys)
    (sortLeft : Elixir.Enum.«sort/1» leftKeys = .ok sortedLeft)
    (sortRight : Elixir.Enum.«sort/1» rightKeys = .ok sortedRight) :
    «compare/4» left right (.integer depth) orderMode =
      «compare_object_members/6» sortedLeft sortedRight leftFields rightFields (.integer (depth + 1)) orderMode := by
  rw [comparison_dispatch _ _ _ _ leftRank rightRank fits, «same_type/5».eq_def]
  change («shared_container?/3» left right orderMode >>= _) = _
  have separate : «shared_container?/3» left right orderMode = .ok Term.false := rfl
  rw [separate, Lynx.Except.ok_bind]
  change (Elixir.BeamJQ.Object.«fields/1» left >>= _) = _
  rw [actualLeft, Lynx.Except.ok_bind, actualRight, Lynx.Except.ok_bind]
  have nextDepth : «+/2» (.integer depth) (.integer 1) = .ok (.integer (depth + 1)) := rfl
  change («+/2» (.integer depth) (.integer 1) >>= _) = _
  rw [nextDepth, Lynx.Except.ok_bind, «compare_objects/4».eq_def]
  simp only [keysLeft, keysRight, sortLeft, sortRight, Lynx.Except.ok_bind]

theorem object_comparison_uses_lexicographic_keys_and_field_scan (left right : Term)
    (leftFields rightFields leftKeys rightKeys : Term) (sortedLeft sortedRight : List ByteArray) (depth : Int)
    (fits : depth + 1 < 10000)
    (leftRank : «rank/1» left = .ok (.integer 6))
    (rightRank : «rank/1» right = .ok (.integer 6))
    (actualLeft : Elixir.BeamJQ.Object.«fields/1» left = .ok leftFields)
    (actualRight : Elixir.BeamJQ.Object.«fields/1» right = .ok rightFields)
    (keysLeft : Erlang.maps.«keys/1» leftFields = .ok leftKeys)
    (keysRight : Erlang.maps.«keys/1» rightFields = .ok rightKeys)
    (sortLeft : Elixir.Enum.«sort/1» leftKeys = .ok (.list (sortedLeft.map binaryKey)))
    (sortRight : Elixir.Enum.«sort/1» rightKeys = .ok (.list (sortedRight.map binaryKey))) :
    let keysOrder := keyListOrder sortedLeft sortedRight
    «compare/4» left right (.integer depth) orderMode =
      if keysOrder = .eq then
        «compare_fields/5» (.list (sortedLeft.map binaryKey)) leftFields rightFields (.integer (depth + 1)) orderMode
      else .ok (orderAtom keysOrder) := by
  rw [compares_objects_after_sorting left right leftFields rightFields leftKeys rightKeys _ _ depth (by omega)
    leftRank rightRank actualLeft actualRight keysLeft keysRight sortLeft sortRight,
    «compare_object_members/6».eq_def, object_key_lists_compare_lexicographically _ _ _ fits,
    Lynx.Except.ok_bind]
  cases keyListOrder sortedLeft sortedRight <;> rfl

private theorem compares_singletons (leftKey rightKey left right : Term)
    (plain : Elixir.BeamJQ.Object.«fields/1» (oneField leftKey left) = .ok (oneField leftKey left)) :
    «compare_bounded/2» (oneField leftKey left) (orderedOneField rightKey right) =
      «compare_object_members/6» (.list [leftKey]) (.list [rightKey])
        (oneField leftKey left) (oneField rightKey right) (.integer 1) orderMode := by
  exact compares_objects_after_sorting _ _ _ _ _ _ _ _ 0 (by decide) rfl rfl plain rfl
    (one_field_keys leftKey left) (one_field_keys rightKey right)
    (sort_single_key leftKey) (sort_single_key rightKey)

private theorem one_key_order {leftKey rightKey result : Term}
    (compared : «compare/4» leftKey rightKey (.integer 2) orderMode = .ok result) :
    «compare_object_keys/4» (.list [leftKey]) (.list [rightKey]) (.integer 1) orderMode =
      .ok result := by
  rw [«compare_object_keys/4».eq_def]
  change «compare/4» (.list [leftKey]) (.list [rightKey]) (.integer 1) orderMode = _
  rw [«compare/4».eq_def]
  change «same_type/5» (.integer 5) (.list [leftKey]) (.list [rightKey]) (.integer 1) orderMode = _
  rw [«same_type/5».eq_def]
  change «compare_arrays/4» (.list [leftKey]) (.list [rightKey]) (.integer 2) orderMode = _
  rw [«compare_arrays/4».eq_def]
  change («compare/4» leftKey rightKey (.integer 2) orderMode >>= _) = _
  rw [compared, Lynx.Except.ok_bind]
  split
  · rw [«compare_arrays/4».eq_def]; rfl
  · rfl

theorem compares_keys_first_law (left right : Term) :
    «object_keys_take_precedence_over_values:ensures/2» left right = .ok Term.true := by
  have keyOrder : «compare/4» aKey eKey (.integer 2) orderMode = .ok (.atom "lt") := by
    rw [«compare/4».eq_def]
    change «same_type/5» (.integer 4) aKey eKey (.integer 2) orderMode = _
    rw [«same_type/5».eq_def]
    rfl
  unfold «object_keys_take_precedence_over_values:ensures/2»
  change («compare_bounded/2» (oneField aKey left) (orderedOneField eKey right) >>= _) = _
  rw [compares_singletons _ _ _ _ (by rfl),
    object_members_skip_values_when_keys_differ (one_key_order keyOrder) (by simp [eqOrder])]
  rfl

private def integerOrder (a b : Int) : Term :=
  .atom (if a < b then "lt" else if a > b then "gt" else "eq")

private theorem integer_value_order (a b : Int) :
    «compare/4» (.integer a) (.integer b) (.integer 1) orderMode = .ok (integerOrder a b) := by
  rw [«compare/4».eq_def]
  change «same_type/5» (.integer 3) (.integer a) (.integer b) (.integer 1) orderMode = _
  rw [«same_type/5».eq_def]
  unfold Elixir.BeamJQ.Number.«compare/2»
  simp [«is_integer/1», Term.true]
  unfold Elixir.BeamJQ.Number.«order/2»
  by_cases lower : a < b
  · have apart : a ≠ b := by omega
    simp [«==/2_integers», apart, «</2_integers», lower, integerOrder, Term.true, Term.false]
  · by_cases greater : a > b
    · have apart : a ≠ b := by omega
      simp [«==/2_integers», apart, «</2_integers», lower, greater, integerOrder, Term.false]
    · have same : a = b := by omega
      subst b
      simp [integerOrder]

private theorem as_integer (value : Term) (required : «is_integer/1» value = .ok Term.true) :
    ∃ integer, value = .integer integer := by
  cases value <;> simp [«is_integer/1», Term.true, Term.false] at required
  exact ⟨_, rfl⟩

theorem compares_matching_fields_law (left right : Term)
    (required : «equal_keys_compare_their_values:requires/2» left right = .ok Term.true) :
    «equal_keys_compare_their_values:ensures/2» left right = .ok Term.true := by
  simp only [«equal_keys_compare_their_values:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at required
  obtain ⟨a, rfl⟩ := as_integer left required.1
  obtain ⟨b, rfl⟩ := as_integer right required.2
  have keyOrder : «compare/4» aKey aKey (.integer 2) orderMode = .ok eqOrder := by
    rw [«compare/4».eq_def]
    change «same_type/5» (.integer 4) aKey aKey (.integer 2) orderMode = _
    rw [«same_type/5».eq_def]
    rfl
  have compared := integer_value_order a b
  have scanned : FieldScan (oneField aKey (.integer a)) (oneField aKey (.integer b))
      (.integer 1) orderMode [aKey] (integerOrder a b) := by
    by_cases equal : integerOrder a b = eqOrder
    · exact .equal (by rfl) (by rfl) (compared.trans (congrArg Except.ok equal)) (equal ▸ .empty)
    · exact .decisive (by rfl) (by rfl) compared equal
  unfold «equal_keys_compare_their_values:ensures/2»
  change («compare_bounded/2» (oneField aKey (.integer a)) (orderedOneField aKey (.integer b)) >>= _) = _
  rw [compares_singletons _ _ _ _ (by rfl),
    object_members_compare_values_when_keys_match (one_key_order keyOrder) scanned]
  by_cases less : a < b <;> by_cases greater : a > b <;>
    simp [integerOrder, «</2_integers», «>/2_integers», less, greater, «=:=/2», Term.true, Term.false]

end Elixir.BeamJQ.ObjectComparisonLawsTest
