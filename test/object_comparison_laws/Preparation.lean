module

public import Objects

@[expose] public section

namespace Elixir.BeamJQ.ObjectComparisonLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Comparison

def rawNames (fields : List (Term × Term)) := (Term.mapEntries fields).map Prod.fst

abbrev BinaryFields (fields : List (Term × Term)) :=
  ∀ p ∈ fields, ∃ b, p.1 = binaryKey b

def Prepared (fields : List (Term × Term)) (names : List ByteArray) : Prop :=
  (names.map binaryKey).Perm (rawNames fields) ∧ Term.Ascending (names.map binaryKey)

theorem prepare (fields : List (Term × Term)) (binary : BinaryFields fields) :
    ∃ names : List ByteArray,
      Erlang.maps.«keys/1» (.map fields) = .ok (.list (rawNames fields)) ∧
      Elixir.Enum.«sort/1» (.list (rawNames fields)) = .ok (.list (names.map binaryKey)) ∧
      Prepared fields names := by
  have all : ∀ x ∈ Term.sort (rawNames fields), ∃ b, x = binaryKey b := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (Term.mem_sort.mp hx)
    exact binary p (Term.mem_of_mem_mapEntries hp)
  have packed (xs : List Term) (ok : ∀ x ∈ xs, ∃ b, x = binaryKey b) :
      ∃ bs : List ByteArray, xs = bs.map binaryKey := by
    induction xs with
    | nil => exact ⟨[], rfl⟩
    | cons x xs ih =>
      obtain ⟨b, rfl⟩ := ok x List.mem_cons_self
      obtain ⟨bs, rfl⟩ := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
      exact ⟨b :: bs, rfl⟩
  obtain ⟨names, sorted⟩ := packed _ all
  refine ⟨names, rfl, ?_⟩
  unfold Prepared
  rw [← sorted]
  refine ⟨?_, Term.sort_perm _, Term.ascending_sort _⟩
  have native (items : List Term) :
      Elixir.Enum.«sort/1» (.list items) = Erlang.lists.«sort/1» (.list items) := by
    cases items <;> rfl
  rw [native]
  simp [Erlang.lists.«sort/1»]

private theorem distinct (fields : List (Term × Term)) : (rawNames fields).Nodup := by
  unfold rawNames List.Nodup
  rw [List.pairwise_map]
  apply (Term.mapEntries_distinct fields).imp
  intro a b different same
  apply different
  change a.1 = b.1 at same
  rw [same, Term.compareExact_self]

-- Work with visible keys, even when the model retains shadowed entries.
theorem present {fields : List (Term × Term)} (binary : BinaryFields fields) (key : ByteArray) :
    binaryKey key ∈ rawNames fields ↔ (Term.mapLookup fields (binaryKey key)).isSome = true := by
  rw [← Term.mapLookup_mapEntries fields, Term.mapLookup_isSome]
  constructor
  · intro member
    obtain ⟨p, hp, same⟩ := List.mem_map.mp member
    exact ⟨p, hp, by rw [same, Term.compareExact_self]⟩
  · rintro ⟨p, hp, equal⟩
    obtain ⟨b, hb⟩ := binary p (Term.mem_of_mem_mapEntries hp)
    rw [hb] at equal
    obtain rfl := (Term.binary_compareExact_eq key b).mp equal
    exact List.mem_map.mpr ⟨p, hp, hb⟩

-- Equal key sets force identical sorted lists, independently of values,
-- object insertion history and the order in which Map.keys enumerates them.
theorem same_names {l r : List (Term × Term)} {a b : List ByteArray}
    (lb : BinaryFields l) (rb : BinaryFields r) (pa : Prepared l a) (pb : Prepared r b)
    (same : ∀ k, (Term.mapLookup l (binaryKey k)).isSome = (Term.mapLookup r (binaryKey k)).isSome) :
    a.map binaryKey = b.map binaryKey := by
  have perm : (rawNames l).Perm (rawNames r) := by
    apply (List.perm_ext_iff_of_nodup (distinct l) (distinct r)).mpr
    intro key
    have both (k : ByteArray) : binaryKey k ∈ rawNames l ↔ binaryKey k ∈ rawNames r := by
      rw [present lb, present rb, same]
    constructor
    · intro h
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp (pa.1.symm.mem_iff.mp h)
      exact (both k).mp h
    · intro h
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp (pb.1.symm.mem_iff.mp h)
      exact (both k).mpr h
  refine List.Perm.eq_of_pairwise ?_ pa.2 pb.2 (pa.1.trans (perm.trans pb.1.symm))
  intro x y hx hy xy yx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
  apply congrArg binaryKey
  apply (Term.binary_compare_eq i j).mp
  unfold Term.sortLE at xy yx
  rw [Term.compare_swap] at yx
  cases h : Term.compare ((binaryKey i).fuel (binaryKey j)) (binaryKey i) (binaryKey j) <;>
    simp_all [binaryKey]

private theorem equal_lists (a b : List ByteArray) :
    keyListOrder a b = .eq ↔ a.map binaryKey = b.map binaryKey := by
  induction a generalizing b with
  | nil => cases b <;> simp [keyListOrder]
  | cons x xs ih =>
    cases b with
    | nil => simp [keyListOrder]
    | cons y ys =>
      by_cases eq : x = y
      · subst y
        have tie : binaryKeyOrder x x = .eq := Term.compare_self _
        simp [keyListOrder, tie, ih]
      · have different : binaryKeyOrder x y ≠ .eq :=
          fun h => eq ((Term.binary_compare_eq x y).mp h)
        have distinctKeys : binaryKey x ≠ binaryKey y := by
          intro same
          apply different
          unfold binaryKeyOrder
          rw [same, Term.compare_self]
        cases h : binaryKeyOrder x y <;> simp_all [keyListOrder]

theorem keys_tie_iff {l r : List (Term × Term)} {a b : List ByteArray}
    (lb : BinaryFields l) (rb : BinaryFields r) (pa : Prepared l a) (pb : Prepared r b) :
    keyListOrder a b = .eq ↔
      ∀ k, (Term.mapLookup l (binaryKey k)).isSome = (Term.mapLookup r (binaryKey k)).isSome := by
  rw [equal_lists]
  refine ⟨?_, same_names lb rb pa pb⟩
  intro same k
  apply Bool.eq_iff_iff.mpr
  rw [← present lb, ← present rb, ← pa.1.mem_iff, ← pb.1.mem_iff, same]

-- None encodes a plain map. Ordered objects may carry any insertion history.
def object (fields : List (Term × Term)) : Option (List Term) → Term
  | none => .map fields
  | some keys => .map [
      (.atom "__struct__", .atom "Elixir.BeamJQ.Object"),
      (.atom "fields", .map fields),
      (.atom "reverse_keys", .list keys)]

private theorem read_fields {fields : List (Term × Term)} (binary : BinaryFields fields)
    (keys : Option (List Term)) :
    Elixir.BeamJQ.Object.«fields/1» (object fields keys) = .ok (.map fields) := by
  cases keys with
  | some => rfl
  | none =>
    have plain : Term.mapLookup fields (.atom "__struct__") = none := by
      cases h : Term.mapLookup fields (.atom "__struct__") with
      | none => rfl
      | some value =>
        obtain ⟨p, hp, eq⟩ := (Term.mapLookup_isSome fields (.atom "__struct__")).mp (by simp [h])
        obtain ⟨key, binaryKeyEq⟩ := binary p hp
        simp [binaryKeyEq, binaryKey] at eq
    simp [object, Elixir.BeamJQ.Object.«fields/1», Term.getMapKeys_map, plain]

-- The prior composition theorem takes key extraction and sorting as
-- hypotheses. Derive both here from each object's binary field names.
theorem compare_maps (l r : List (Term × Term)) (lk rk : Option (List Term))
    (lb : BinaryFields l) (rb : BinaryFields r) (depth : Int) (fits : depth + 1 < 10000) :
    ∃ a b : List ByteArray, Prepared l a ∧ Prepared r b ∧
      «compare/4» (object l lk) (object r rk) (.integer depth) orderMode =
        if keyListOrder a b = .eq then
          «compare_fields/5» (.list (a.map binaryKey)) (.map l) (.map r) (.integer (depth + 1)) orderMode
        else .ok (orderAtom (keyListOrder a b)) := by
  obtain ⟨a, ak, asort, ap⟩ := prepare l lb
  obtain ⟨b, bk, bsort, bp⟩ := prepare r rb
  exact ⟨a, b, ap, bp, object_comparison_uses_lexicographic_keys_and_field_scan
    _ _ _ _ _ _ a b depth fits (by cases lk <;> rfl) (by cases rk <;> rfl)
    (read_fields lb lk) (read_fields rb rk) ak bk asort bsort⟩

-- The object, its key lists and an individual key consume distinct depth
-- levels. At depth 9999 only the third level is out of budget. Comparing
-- lengths when one list is empty does not visit an individual key.
def lastLevel : List ByteArray → List ByteArray → Term
  | [], [] => eqOrder
  | [], _ :: _ => .atom "lt"
  | _ :: _, [] => .atom "gt"
  | _ :: _, _ :: _ => .atom "too_deep"

private theorem past_limit (x y : Term) (depth : Int) (deep : 10000 < depth) :
    «compare/4» x y (.integer depth) orderMode = .ok (.atom "too_deep") := by
  rw [«compare/4».eq_def]
  have bounded : Erlang.erlang.«/=/2» orderMode (.atom "unbounded") = .ok Term.true := rfl
  simp [bounded, Erlang.erlang.«>/2_integers», deep, Term.true]

private theorem last_keys (l r : Term) (a b : List ByteArray) :
    «compare_object_members/6» (.list (a.map binaryKey)) (.list (b.map binaryKey)) l r
      (.integer 10000) orderMode = .ok (lastLevel a b) := by
  rw [«compare_object_members/6».eq_def, «compare_object_keys/4».eq_def]
  change («compare/4» (.list (a.map binaryKey)) (.list (b.map binaryKey)) _ _ >>= _) = _
  rw [«compare/4».eq_def]
  cases a <;> cases b <;>
    change («same_type/5» (.integer 5) _ _ _ _ >>= _) = _ <;>
    rw [«same_type/5».eq_def] <;>
    change («compare_arrays/4» _ _ (.integer 10001) _ >>= _) = _ <;>
    rw [«compare_arrays/4».eq_def]
  · change «compare_fields/5» .nil _ _ _ _ = _
    rw [«compare_fields/5».eq_def]
    rfl
  · rfl
  · rfl
  · have stop (x y : Term) :
        «compare/4» x y (.integer 10001) (.atom "ordering") = .ok (.atom "too_deep") :=
      past_limit x y 10001 (by decide)
    simp [stop, lastLevel]

theorem compare_maps_at_limit (l r : List (Term × Term)) (lk rk : Option (List Term))
    (lb : BinaryFields l) (rb : BinaryFields r) (depth : Int) (deep : 9999 ≤ depth) :
    ∃ a b : List ByteArray, Prepared l a ∧ Prepared r b ∧
      «compare/4» (object l lk) (object r rk) (.integer depth) orderMode =
        .ok (if depth = 9999 then lastLevel a b else .atom "too_deep") := by
  obtain ⟨a, ak, asort, ap⟩ := prepare l lb
  obtain ⟨b, bk, bsort, bp⟩ := prepare r rb
  refine ⟨a, b, ap, bp, ?_⟩
  by_cases over : 10000 < depth
  · rw [past_limit _ _ _ over, ite_eq_right (by omega)]
  rw [compares_objects_after_sorting _ _ _ _ _ _ _ _ depth over
    (by cases lk <;> rfl) (by cases rk <;> rfl) (read_fields lb lk) (read_fields rb rk)
    ak bk asort bsort]
  rcases (show depth = 9999 ∨ depth = 10000 by omega) with rfl | rfl
  · exact last_keys _ _ a b
  · rw [«compare_object_members/6».eq_def, «compare_object_keys/4».eq_def]
    change («compare/4» _ _ (.integer 10001) orderMode >>= _) = _
    rw [past_limit _ _ _ (by decide), Lynx.Except.ok_bind]
    rfl

end Elixir.BeamJQ.ObjectComparisonLawsTest
