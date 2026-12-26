module

public import Tree

@[expose] public section

namespace Elixir.BeamJQ.ObjectComparisonLawsTest

open Lynx (Term)
open Elixir.BeamJQ.IEEEPathOrderLawsTest (NumericOrder)
open Elixir.BeamJQ.Comparison
open Erlang.erlang

open scoped Classical
variable {α : Type}

abbrev Child (α : Type) := Tree α → Tree α → Term

noncomputable def scan (child : Child α) : List (Tree α) → List (Tree α) → Term
  | [], [] => eqOrder
  | [], _ :: _ => .atom "lt"
  | _ :: _, [] => .atom "gt"
  | x :: xs, y :: ys =>
    let o := child x y
    if o = eqOrder then scan child xs ys else o

noncomputable def members (child : Child α) (l r : Members α) (ks : List ByteArray) :=
  scan child (ks.map fun k => field k l) (ks.map fun k => field k r)

-- The key list uses one level and examining a key uses a second.
noncomputable def byKeys (child : Child α) (depth : Nat) (l r : Members α) (a b : List ByteArray) :=
  if depth ≥ 10000 then Term.atom "too_deep"
  else if depth = 9999 then lastLevel a b
  else if keyListOrder a b = .eq then members child l r a else orderAtom (keyListOrder a b)

noncomputable def layer (m : NumericOrder α) (child : Child α) (depth : Nat) : Child α
  | .number a, .number b => orderAtom (m.compare a b)
  | .string a, .string b => orderAtom (binaryKeyOrder a b)
  | .array _ xs, .array _ ys => scan child xs ys
  | .obj _ l, .obj _ r => byKeys child depth l r (names m l) (names m r)
  | a, b => orderAtom (compare a.rank b.rank)

noncomputable def reference (m : NumericOrder α) : Nat → Child α
  | 0 => fun _ _ => .atom "too_deep"
  | n+1 => layer m (reference m n) (10000 - n)

def Agrees (m : NumericOrder α) (d : Nat) (child : Child α) : Prop :=
  ∀ a b, «compare/4» (a.encode m) (b.encode m) (.integer d) orderMode = .ok (child a b)

variable {m : NumericOrder α} {d : Nat} {child : Child α}

theorem scan_arrays (rule : Agrees m d child) (xs ys : List (Tree α)) :
    «compare_arrays/4» (.list (xs.map (Tree.encode m))) (.list (ys.map (Tree.encode m)))
      (.integer d) orderMode = .ok (scan child xs ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rw [«compare_arrays/4».eq_def] <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rw [«compare_arrays/4».eq_def]; rfl
    | cons y ys =>
      rw [«compare_arrays/4».eq_def]
      change («compare/4» (x.encode m) (y.encode m) _ _ >>= _) = _
      rw [rule, Lynx.Except.ok_bind, scan]
      by_cases same : child x y = eqOrder
      · rw [same, ite_eq_left rfl]; exact ih ys
      · rw [ite_eq_right same]
        split
        · exact (same (by assumption)).elim
        · rfl

theorem scan_fields (rule : Agrees m d child) (l r : Members α) (ks : List ByteArray)
    (both : ∀ k ∈ ks, (Term.mapLookup (fields m l) (binaryKey k)).isSome ∧
      (Term.mapLookup (fields m r) (binaryKey k)).isSome) :
    FieldScan (.map (fields m l)) (.map (fields m r)) (.integer d) orderMode
      (ks.map binaryKey) (members child l r ks) := by
  unfold members
  induction ks with
  | nil => exact .empty
  | cons k ks ih =>
    obtain ⟨a, b⟩ := both k List.mem_cons_self
    have x := read_field m l k a
    have y := read_field m r k b
    simp only [List.map_cons, scan]
    split
    · rename_i tie
      exact .equal x y ((rule _ _).trans (congrArg Except.ok tie))
        (ih fun i hi => both i (List.mem_cons_of_mem _ hi))
    · exact .decisive x y (rule _ _) (by assumption)

theorem objects_order (depth : Nat) (rule : Agrees m (depth+1) child)
    (l r : Members α) (lk rk : Option (List Term)) :
    «compare/4» (object (fields m l) lk) (object (fields m r) rk) (.integer depth) orderMode =
      .ok (byKeys child depth l r (names m l) (names m r)) := by
  have lb := binary_fields m l
  have rb := binary_fields m r
  by_cases deep : 9999 ≤ depth
  · obtain ⟨a,b,pa,pb,h⟩ := compare_maps_at_limit _ _ lk rk lb rb depth (by omega)
    rw [h, names_eq m l pa, names_eq m r pb, byKeys]
    by_cases h9 : depth = 9999
    · subst depth; rfl
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  obtain ⟨a,b,pa,pb,h⟩ := compare_maps _ _ lk rk lb rb depth (by omega)
  rw [h, names_eq m l pa, names_eq m r pb, byKeys, ite_eq_right (show ¬depth ≥ 10000 by omega), ite_eq_right (show depth ≠ 9999 by omega)]
  by_cases tie : keyListOrder a b = .eq
  · rw [ite_eq_left tie, ite_eq_left tie, ← Int.natCast_add_one]
    apply fields_use_first_decisive_comparison
    apply scan_fields rule
    intro k hk
    have found := (present lb k).mp (pa.1.mem_iff.mp (List.mem_map_of_mem hk))
    exact ⟨found, ((keys_tie_iff lb rb pa pb).mp tie k).symm.trans found⟩
  · simp [tie]

end Elixir.BeamJQ.ObjectComparisonLawsTest
