module

public import Merge

@[expose] public section

namespace Elixir.BeamJQ.ObjectTransformLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Entries

-- A complete insertion history mentions every visible binding once.
-- The enumeration theorems also cover partial or repeated histories.
def Complete (o : Obj) : Prop :=
  o.keys.Perm ((Term.mapEntries o.fields).map Prod.fst)

theorem plain_complete (fs : Fields) : Complete ⟨fs, none⟩ := List.Perm.refl _

theorem entry_keys (o : Obj) : o.entries.map Prod.fst = o.keys := by
  obtain ⟨fs, _ | ks⟩ := o
  · rfl
  · simp [Obj.entries, Obj.keys, Function.comp_def]

theorem visible_once (o : Obj) (complete : Complete o) :
    o.entries.Perm (Term.mapEntries o.fields) ∧ (o.entries.map Prod.fst).Nodup := by
  have restore : ((Term.mapEntries o.fields).map Prod.fst).map
      (fun k => (k, get o.fields k)) = Term.mapEntries o.fields := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro e he
    simp [get, Term.mapLookup_of_mem_mapEntries he]
  constructor
  · have rearranged := complete.map (fun k => (k, get o.fields k))
    rw [restore] at rearranged
    obtain ⟨fs, _ | ks⟩ := o
    · exact List.Perm.refl _
    · exact rearranged
  · rw [entry_keys]
    apply complete.nodup_iff.mpr
    unfold List.Nodup
    rw [List.pairwise_map]
    apply (Term.mapEntries_distinct o.fields).imp
    intro a b diff same
    apply diff
    change a.1 = b.1 at same
    rw [same, Term.compareExact_self]

-- Both output layouts contain the same sequence of key/value pairs.
theorem both_layouts (fuel : Nat) (o : Obj) (valid : o.valid) (complete : Complete o) :
    ∃ es : Fields, es.Perm (Term.mapEntries o.fields) ∧ es.map Prod.fst = o.keys ∧
      (es.map Prod.fst).Nodup ∧
      «public/1» (dispatch fuel) o.encode = .ok (output o.order.isSome es) ∧
      «run/1» (dispatch fuel) o.encode = .ok (output true es) :=
  ⟨o.entries, (visible_once o complete).1, entry_keys o, (visible_once o complete).2,
    public_entries fuel o valid, internal_entries fuel o valid⟩

private theorem overlay_fields (s : Acc) (es : Fields) :
    (overlay s es).fields = Term.mapPutAll s.fields es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => exact ih (write s e.1 e.2)

theorem shallow_lookup (l r : Obj) (q : Term) :
    Term.mapLookup (overlay (initial l) r.entries).fields q =
      (Term.mapLookup r.entries.reverse q).or (Term.mapLookup l.fields q) := by
  rw [overlay_fields, Term.mapLookup_mapPutAll]; rfl

-- Merging can only append keys. Track first insertions independently
-- of values so recursive collisions cannot change the outer order.
def appendNew (known : Term → Bool) : List Term → List Term
  | [] => []
  | k :: ks =>
    let next := appendNew (fun q =>
      if Term.compareExact (q.fuel k) q k = .eq then true else known q) ks
    if known k then next else k :: next

def mergedKeys (s : Acc) (es : Fields) :=
  s.keys ++ appendNew (fun q => (Term.mapLookup s.fields q).isSome) (es.map Prod.fst)

private theorem after_write (s : Acc) (k old new : Term) (es : Fields) :
    mergedKeys (write s k new) es = mergedKeys s ((k, old) :: es) := by
  have next : (fun q => (Term.mapLookup (Term.mapPut k new s.fields) q).isSome) =
      (fun q => if Term.compareExact (q.fuel k) q k = .eq then true
        else (Term.mapLookup s.fields q).isSome) := by
    funext q
    rw [Term.mapLookup_mapPut]; split <;> rfl
  simp only [mergedKeys, write, List.map_cons, appendNew, next]
  split <;> simp

theorem shallow_keys (s : Acc) (es : Fields) : (overlay s es).keys = mergedKeys s es := by
  induction es generalizing s with
  | nil => simp [overlay, mergedKeys, appendNew]
  | cons e es ih => exact (ih (write s e.1 e.2)).trans (after_write s e.1 e.2 e.2 es)

theorem recursive_keys (child : Child) (es : Fields) (s out : Acc)
    (success : combine child es s = some out) : out.keys = mergedKeys s es := by
  induction es generalizing s with
  | nil => cases success; simp [mergedKeys, appendNew]
  | cons e es ih =>
    obtain ⟨k,v⟩ := e
    rw [combine] at success
    obtain ⟨value, _, rest⟩ := Option.bind_eq_some_iff.mp success
    exact (ih _ rest).trans (after_write s k v value es)

end Elixir.BeamJQ.ObjectTransformLawsTest
