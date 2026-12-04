module

public import FallbackOrder
public import SignedBatches
public import IntegerPathOrder
public import Order

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest.SignedBatches

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.PathOrder
open Elixir.BeamJQ.IEEEPathOrderLawsTest.Fallback
open Elixir.BeamJQ.ObjectDeletionLawsTest (compare_int orderTerm)

def rawSignedHead : Term → Int
  | .cons (.integer index) _ => index
  | _ => 0

def signedHead : Term → Int
  | .tuple ⟨[.atom "array", items]⟩ => rawSignedHead items
  | path => rawSignedHead path

private theorem signed_entry_head (tagged : Bool) (index : Int) (tail : List Term) :
    signedHead (pathEntry tagged (.integer index :: tail)) = index := by
  cases tagged <;> rfl

def HasSignedHead (path : Term) : Prop :=
  ∃ (tagged : Bool) (index : Int) (tail : List Term), path = pathEntry tagged (.integer index :: tail)

abbrev SignedOrder (a b : Term) : Prop := signedHead a ≤ signedHead b

private theorem strict_head_comparison (a b : Int) (left right : List Term) (leftTag rightTag : Bool)
    (unequal : a ≠ b) :
    «before?/2» (pathEntry leftTag (.integer a :: left)) (pathEntry rightTag (.integer b :: right)) =
      .ok (flag (decide (a < b))) := by
  have cmp := compare_int a b 1
  by_cases before : a < b
  · have compared : Elixir.BeamJQ.Comparison.«compare/4» (.integer a) (.integer b) (.integer 1)
        (.atom "unbounded") = .ok (.atom "lt") := by
      simpa [Int.compare_eq_lt.mpr before, orderTerm] using cmp
    rw [before_distinct_path_heads _ _ _ _ _ _ _ compared (by intro same; injection same with impossible; contradiction)]
    simp [before, flag] <;> rfl
  · have after : b < a := by omega
    have compared : Elixir.BeamJQ.Comparison.«compare/4» (.integer a) (.integer b) (.integer 1)
        (.atom "unbounded") = .ok (.atom "gt") := by
      simpa [Int.compare_eq_gt.mpr after, orderTerm] using cmp
    rw [before_distinct_path_heads _ _ _ _ _ _ _ compared (by intro same; injection same with impossible; contradiction)]
    simp [before, flag] <;> rfl

private theorem respects_signed_heads (depth : Nat) :
    respects (Dispatcher.ofTable Erlang.program.fun_table depth)
      (.function false "Elixir.BeamJQ.PathOrder" "before?" 2 #[]) HasSignedHead SignedOrder := by
  intro left right isLeft isRight
  obtain ⟨leftTag, a, leftTail, rfl⟩ := isLeft
  obtain ⟨rightTag, b, rightTail, rfl⟩ := isRight
  simp only [SignedOrder, signed_entry_head]
  by_cases same : a = b
  · subst b
    exact ⟨fun _ => Int.le_refl _, fun _ => Int.le_refl _⟩
  · rw [Erlang.program.«Elixir.BeamJQ.PathOrder:before?/2».pure, strict_head_comparison a b leftTail rightTail leftTag rightTag same]
    by_cases before : a < b <;>
      simp [flag, before, Term.true, Term.false] <;> omega

private theorem batch_has_group (groups : List Group) (path : List Term) (present : path ∈ batchPaths groups) :
    ∃ group ∈ groups, path ∈ group.paths := by
  induction groups with
  | nil => cases present
  | cons group rest ih =>
    rcases List.mem_append.mp present with here | later
    · exact ⟨group, List.mem_cons_self, here⟩
    · obtain ⟨other, member, contains⟩ := ih later
      exact ⟨other, List.mem_cons_of_mem _ member, contains⟩

private theorem batch_signed_heads (tagged : Bool) (groups : List Group) :
    (batchPaths groups).map (signedHead ∘ pathEntry tagged) =
      groups.flatMap (fun group => List.replicate group.paths.length group.selector) := by
  induction groups with
  | nil => rfl
  | cons group rest ih =>
    have constant : ∀ path ∈ group.paths, (signedHead ∘ pathEntry tagged) path = group.selector := by
      intro path member
      obtain ⟨_, rfl⟩ := group.path_head path member
      exact signed_entry_head tagged _ _
    simp [batchPaths, List.flatMap_cons, ih, List.map_eq_replicate_iff.mpr constant]

private theorem group_heads_ordered (groups : List Group)
    (ordered : groups.Pairwise (fun a b => a.selector < b.selector)) :
    (groups.flatMap (fun group => List.replicate group.paths.length group.selector)).Pairwise (· ≤ ·) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_, ordered.imp ?_⟩
  · intro group _
    exact List.pairwise_replicate.mpr (Or.inr (Int.le_refl _))
  · intro a b before x hx y hy
    rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
    exact Int.le_of_lt before

/-- All paths for a given signed selector form one run. The counts and run
order agree with the signed-alias traversal schedule, for any input
permutation and any number or content of descendant paths. -/
theorem fallback_groups_signed_aliases (depth : Nat) (tagged : Bool)
    (input : List (List Term)) (slots : List Slot)
    (permuted : input.Perm (batchPaths (signedGroups slots))) (output : Term)
    (fallback : «ordered_values?/1» (Term.list (input.map (pathEntry tagged))) = .ok Term.false)
    (evaluated : «sort/1» (Dispatcher.ofTable Erlang.program.fun_table depth)
      (Term.list (input.map (pathEntry tagged))) = .ok output) :
    ∃ sorted : List Term, output = Term.list sorted ∧ sorted.Perm (input.map (pathEntry tagged)) ∧
      sorted.map signedHead =
        (signedGroups slots).flatMap (fun group => List.replicate group.paths.length group.selector) := by
  have valid : ∀ path ∈ input.map (pathEntry tagged), HasSignedHead path := by
    intro path member
    obtain ⟨keys, inInput, rfl⟩ := List.mem_map.mp member
    obtain ⟨group, _, within⟩ := batch_has_group _ keys (permuted.mem_iff.mp inInput)
    obtain ⟨tail, rfl⟩ := group.path_head keys within
    exact ⟨tagged, group.selector, tail, rfl⟩
  obtain ⟨sorted, shape, samePaths, inOrder⟩ :=
    fallback_orders_paths _ (input.map (pathEntry tagged)) output HasSignedHead SignedOrder valid
      (fun _ _ _ => Int.le_trans) (respects_signed_heads depth) fallback evaluated
  refine ⟨sorted, shape, samePaths, ?_⟩
  let scheduled := (signedGroups slots).flatMap (fun group => List.replicate group.paths.length group.selector)
  have headsPermuted : (sorted.map signedHead).Perm scheduled := by
    have same := (samePaths.trans (permuted.map (pathEntry tagged))).map signedHead
    rw [List.map_map, batch_signed_heads] at same
    exact same
  exact List.Perm.eq_of_pairwise (fun a b _ _ => Int.le_antisymm)
    (List.pairwise_map.mpr inOrder) (group_heads_ordered _ (signed_groups_ordered slots)) headsPermuted

private theorem singleton_schedule (groups : List Group)
    (singleton : ∀ group ∈ groups, group.paths.length = 1) :
    (groups.flatMap (fun group => List.replicate group.paths.length group.selector)) =
      groups.map Group.selector := by
  induction groups with
  | nil => rfl
  | cons group rest ih =>
    have one := singleton group List.mem_cons_self
    have restOne : ∀ next ∈ rest, next.paths.length = 1 := fun next member =>
      singleton next (List.mem_cons_of_mem _ member)
    simp [List.flatMap_cons, one, ih restOne]

private theorem strict_schedule_injective (paths : List Term)
    (ordered : paths.Pairwise (fun a b => signedHead a < signedHead b)) :
    ∀ a b, a ∈ paths → b ∈ paths → signedHead a = signedHead b → a = b := by
  induction paths with
  | nil => simp
  | cons path rest ih =>
    intro a b ha hb same
    obtain ⟨earlier, tailOrdered⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp ha with rfl | left <;> rcases List.mem_cons.mp hb with rfl | right
    · rfl
    · have := earlier b right
      omega
    · have := earlier a left
      omega
    · exact ih tailOrdered a b left right same

/-- When each signed selector has one descendant path, the selector run
schedule fixes the entire output. Apply it directly to the deletion proof. -/
theorem deletes_ieee_permuted_singletons (depth : Nat) (input : List (List Term)) (slots : List Slot)
    (permuted : input.Perm (batchPaths (signedGroups slots)))
    (singleton : ∀ group ∈ signedGroups slots, group.paths.length = 1)
    (output : Term)
    (fallback : «ordered_values?/1» (encodePaths input) = .ok Term.false)
    (evaluated : «sort/1» (Dispatcher.ofTable Erlang.program.fun_table depth) (encodePaths input) = .ok output)
    (valid : ValidSlots 0 slots)
    (within : ∀ path ∈ batchPaths (signedGroups slots), path.length ≤ 10000) :
    Elixir.BeamJQ.Path.«delete_mixed/2» (Dispatcher.ofTable Erlang.program.fun_table depth)
      (array (slots.map (Slot.before .negative))) (encodePaths input) =
    .ok (success (array (slots.map (Slot.after .nonnegative)))
      (phaseChanged .negative slots || phaseChanged .nonnegative slots)) := by
  obtain ⟨sorted, rfl, samePaths, schedule⟩ :=
    fallback_groups_signed_aliases depth false input slots permuted output fallback evaluated
  let canonical := (batchPaths (signedGroups slots)).map Term.list
  have canonicalSchedule : canonical.map signedHead = (signedGroups slots).map Group.selector := by
    unfold canonical
    change (((batchPaths (signedGroups slots)).map (pathEntry false)).map signedHead) = _
    rw [List.map_map, batch_signed_heads, singleton_schedule _ singleton]
  have strict : (canonical.map signedHead).Pairwise (· < ·) := by
    rw [canonicalSchedule]
    exact List.pairwise_map.mpr (signed_groups_ordered slots)
  have canonicalOrder : canonical.Pairwise SignedOrder :=
    (List.pairwise_map (f := signedHead)).mp (strict.imp Int.le_of_lt)
  have resultOrder : sorted.Pairwise SignedOrder := by
    apply (List.pairwise_map (f := signedHead)).mp
    rw [schedule, singleton_schedule _ singleton, ← canonicalSchedule]
    exact strict.imp Int.le_of_lt
  have exactPermutation : sorted.Perm canonical := samePaths.trans (permuted.map Term.list)
  have exactly := List.Perm.eq_of_pairwise (le := SignedOrder)
    (fun a b ha hb before after =>
      strict_schedule_injective canonical ((List.pairwise_map (f := signedHead)).mp strict) a b
        (exactPermutation.mem_iff.mp ha) hb (Int.le_antisymm before after))
    resultOrder canonicalOrder exactPermutation
  rw [exactly] at evaluated
  exact deletes_mixed_signed_batch _ _ slots valid evaluated within

end Elixir.BeamJQ.IEEEPathOrderLawsTest.SignedBatches
