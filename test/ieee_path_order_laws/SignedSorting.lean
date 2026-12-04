module

public import SignedBatches
public import IntegerPathOrder

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest.SignedBatches

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.ObjectDeletionLawsTest (encoded entry sortFlag sort_ordered_correct integer_before eligible_integer_paths)
open Elixir.BeamJQ.PathOrder
open Elixir.BeamJQ.Path

abbrev PathKeys := List Term

private theorem batch_flatmap (groups : List Group) : batchPaths groups = groups.flatMap Group.paths := by
  induction groups with
  | nil => rfl
  | cons group rest ih => simp [batchPaths, List.flatMap_cons, ih]

private theorem batch_ordered (le : PathKeys → PathKeys → Prop) (groups : List Group)
    (groupOrder : groups.Pairwise (fun a b => a.selector < b.selector))
    (childrenOrdered : ∀ group ∈ groups, group.paths.Pairwise le)
    (cross : ∀ a b : Group, a ∈ groups → b ∈ groups → a.selector < b.selector →
      ∀ x ∈ a.paths, ∀ y ∈ b.paths, le x y) :
    (batchPaths groups).Pairwise le := by
  induction groups with
  | nil => exact .nil
  | cons group following ih =>
    refine List.pairwise_append.mpr ⟨childrenOrdered group (by simp), ?_, ?_⟩
    · exact ih (List.pairwise_cons.mp groupOrder).2
        (fun a ha => childrenOrdered a (List.mem_cons_of_mem _ ha))
        (fun a b ha hb => cross a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))
    · intro x hx y hy
      rw [batch_flatmap] at hy
      obtain ⟨next, member, contains⟩ := List.mem_flatMap.mp hy
      exact cross group next (by simp) (List.mem_cons_of_mem _ member)
        ((List.pairwise_cons.mp groupOrder).1 _ member) x hx y contains

theorem sorts_signed_batch (dispatch : Dispatcher) (input : List PathKeys) (slots : List Slot)
    (le : PathKeys → PathKeys → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a)
    (distinct : ∀ a ∈ input, ∀ b ∈ input, le a b → le b a → a = b)
    (rearranged : input.Perm (batchPaths (signedGroups slots)))
    (eligible : «ordered_values?/1» (encodePaths input) = .ok Term.true)
    (compares : ∀ a ∈ input, ∀ b ∈ input, «before?/2» (Term.list a) (Term.list b) =
      .ok (sortFlag (le a b)))
    (childrenOrdered : ∀ group ∈ signedGroups slots, group.paths.Pairwise (fun a b => le a b = true))
    (cross : ∀ a b : Group, a ∈ signedGroups slots → b ∈ signedGroups slots → a.selector < b.selector →
      ∀ x ∈ a.paths, ∀ y ∈ b.paths, le x y) :
    «sort/1» dispatch (encodePaths input) = .ok (encodePaths (batchPaths (signedGroups slots))) := by
  obtain ⟨sorted, evaluated, permuted, ordered, _, _⟩ :=
    sort_ordered_correct Term.list le trans total input compares
  have canonical := batch_ordered (fun a b => le a b = true) (signedGroups slots)
    (signed_groups_ordered slots) childrenOrdered cross
  have equal := List.Perm.eq_of_pairwise
    (le := fun a b : PathKeys => le a b = true)
    (fun a b ha hb => distinct a (permuted.mem_iff.mp ha) b (rearranged.mem_iff.mpr hb))
    ordered canonical (permuted.trans rearranged)
  rw [equal] at evaluated
  unfold «sort/1»
  rw [eligible]
  exact evaluated

def readInteger : Term → Int
  | .integer value => value
  | _ => 0

def integerPathLE (left right : PathKeys) : Bool :=
  (List.compareLex compare (left.map readInteger) (right.map readInteger)).isLE

private theorem integer_round_trip (path : List Int) :
    (path.map Term.integer).map readInteger = path := by
  simp [List.map_map, Function.comp_def, readInteger]

private theorem integerPathLE_total (left right : PathKeys) :
    integerPathLE left right || integerPathLE right left := by
  unfold integerPathLE
  rw [← Std.OrientedCmp.isGE_eq_isLE (cmp := List.compareLex (compare : Int → Int → Ordering))]
  cases List.compareLex compare (right.map readInteger) (left.map readInteger) <;> rfl

private theorem integer_keys_distinct {left right : List Int}
    (before : integerPathLE (left.map Term.integer) (right.map Term.integer))
    (after : integerPathLE (right.map Term.integer) (left.map Term.integer)) : left = right := by
  simp only [integerPathLE, integer_round_trip] at before after
  rw [← Std.OrientedCmp.isGE_eq_isLE (cmp := List.compareLex (compare : Int → Int → Ordering))] at after
  apply (Std.LawfulEqCmp.compare_eq_iff_eq (cmp := List.compareLex (compare : Int → Int → Ordering))).mp
  cases order : List.compareLex compare left right <;> simp_all

private theorem grouped_integer_heads (a b : Group) (before : a.selector < b.selector)
    (x : PathKeys) (hx : x ∈ a.paths) (y : PathKeys) (hy : y ∈ b.paths) : integerPathLE x y := by
  have head (g : Group) (path : PathKeys) (member : path ∈ g.paths) :
      ∃ tail, path = .integer g.selector :: tail := by
    rcases List.mem_cons.mp member with same | later
    · exact ⟨g.children.first.keys, same⟩
    · obtain ⟨child, _, rfl⟩ := List.mem_map.mp later
      exact ⟨child.keys, rfl⟩
  obtain ⟨_, rfl⟩ := head a x hx
  obtain ⟨_, rfl⟩ := head b y hy
  simp [integerPathLE, readInteger, List.compareLex_cons_cons, Int.compare_eq_lt.mpr before]

-- The input order is arbitrary. Only the specification of the descendants
-- inside each expected group uses lexicographic order.
theorem deletes_unsorted_integer_aliases (dispatch : Dispatcher) (input : List (List Int))
    (slots : List Slot)
    (rearranged : (input.map (List.map Term.integer)).Perm (batchPaths (signedGroups slots)))
    (childrenOrdered : ∀ group ∈ signedGroups slots, group.paths.Pairwise (fun a b => integerPathLE a b = true))
    (valid : ValidSlots 0 slots)
    (within : ∀ path ∈ batchPaths (signedGroups slots), path.length ≤ 10000) :
    «delete_mixed/2» dispatch (array (slots.map (Slot.before .negative)))
      (encodePaths (input.map (List.map Term.integer))) =
    .ok (success (array (slots.map (Slot.after .nonnegative)))
      (phaseChanged .negative slots || phaseChanged .nonnegative slots)) := by
  apply deletes_mixed_signed_batch dispatch _ slots valid _ within
  refine sorts_signed_batch dispatch _ slots integerPathLE ?_ integerPathLE_total ?_
    rearranged ?_ ?_ childrenOrdered (fun a b _ _ => grouped_integer_heads a b)
  · exact fun _ _ _ => Std.TransCmp.isLE_trans (cmp := List.compareLex (compare : Int → Int → Ordering))
  · intro a ha b hb before after
    obtain ⟨left, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨right, _, rfl⟩ := List.mem_map.mp hb
    rw [integer_keys_distinct before after]
  · simpa [encoded, entry, encodePaths, Elixir.BeamJQ.ObjectDeletionLawsTest.ints, List.map_map, Function.comp_def] using
      eligible_integer_paths (input.map fun path => (false, path))
  · intro a ha b hb
    obtain ⟨left, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨right, _, rfl⟩ := List.mem_map.mp hb
    simp only [integerPathLE, integer_round_trip]
    exact integer_before (false, left) (false, right)

end Elixir.BeamJQ.IEEEPathOrderLawsTest.SignedBatches
