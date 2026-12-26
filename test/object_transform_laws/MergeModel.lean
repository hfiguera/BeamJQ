module

public import Writes

@[expose] public section

namespace Elixir.BeamJQ.ObjectTransformLawsTest

open Lynx (Term)
open Elixir.BeamJQ.ObjectLawsTest (orderedObject)

def view : Term → Option Obj
  | .map fs =>
    match Term.getMapKeys [.atom "__struct__", .atom "fields", .atom "reverse_keys"] (.map fs) with
    | [.atom "Elixir.BeamJQ.Object", .map data, keys] =>
      some ⟨data, some (keys.properList?.getD []).reverse⟩
    | _ => some ⟨fs, none⟩
  | _ => none

theorem view_object (o : Obj) (valid : o.valid) : view o.encode = some o := by
  obtain ⟨fs, _ | ks⟩ := o
  · change Term.mapLookup fs (.atom "__struct__") = none at valid
    simp [view, Obj.encode, Term.getMapKeys_map, valid]
  · change some (Obj.mk fs (some ((Term.list ks.reverse).properList?.getD []).reverse)) = _
    simp

-- Arrays and every other non-map value are opaque leaves. Only maps
-- need a representation invariant, recursively on their visible values.
inductive Safe : Term → Prop
  | leaf (v : Term) (scalar : view v = none) : Safe v
  | obj (o : Obj) (valid : o.valid)
      (children : ∀ k v, Term.mapLookup o.fields k = some v → Safe v) : Safe o.encode

def Children (fs : Fields) := ∀ k v, Term.mapLookup fs k = some v → Safe v
def Ready (s : Acc) := s.obj.valid ∧ Children s.fields

theorem read_safe {fs : Fields} (children : Children fs) (k : Term) : Safe (get fs k) := by
  unfold get
  cases h : Term.mapLookup fs k with
  | none => exact .leaf _ rfl
  | some v => exact children k v h

theorem entry_safe (o : Obj) (valid : o.valid) (children : Children o.fields) :
    ∀ e ∈ o.entries, Safe e.2 := by
  intro e member
  obtain ⟨fs, _ | ks⟩ := o
  · exact children e.1 _ (Term.mapLookup_of_mem_mapEntries member)
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp member
    exact read_safe children k

theorem initial_ready (o : Obj) (valid : o.valid) (children : Children o.fields) :
    Ready (initial o) := by
  refine ⟨?_, children⟩
  obtain ⟨fs, _ | ks⟩ := o
  · intro k hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    change (Term.mapLookup fs e.1).isSome
    rw [Term.mapLookup_of_mem_mapEntries he]; rfl
  · exact valid

theorem write_ready {s : Acc} (ready : Ready s) (k v : Term) (safe : Safe v) :
    Ready (write s k v) := by
  constructor
  · intro q hq
    change q ∈ (write s k v).keys at hq
    change (Term.mapLookup (Term.mapPut k v s.fields) q).isSome
    rw [Term.mapLookup_mapPut]
    split
    · rfl
    · rename_i miss
      apply ready.1
      have different : q ≠ k := by intro h; subst k; exact miss (Term.compareExact_self _)
      unfold write at hq
      split at hq <;> simp_all
  · intro q x found
    simp only [write, Term.mapLookup_mapPut] at found
    split at found
    · cases found; exact safe
    · exact ready.2 q x found

abbrev Child := Term → Term → Option Term

-- None is the first reached object/object collision beyond the budget.
def combine (child : Child) : Fields → Acc → Option Acc
  | [], s => some s
  | (k,v) :: es, s => do
    let value ← child (get s.fields k) v
    combine child es (write s k value)

def merge (child : Child) (l r : Obj) : Option Term :=
  (combine child r.entries (initial l)).map Acc.encode

def member (n : Nat) (x y : Term) : Option Term :=
  match view x, view y with
  | some l, some r =>
    match n with
    | 0 => none
    | i+1 => merge (member i) l r
  | _, _ => some y

end Elixir.BeamJQ.ObjectTransformLawsTest
