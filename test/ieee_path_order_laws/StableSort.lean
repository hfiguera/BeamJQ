module

public import StablePasses
public import FallbackOrder
import all FallbackOrder

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest.Fallback

open Lynx (Dispatcher Term)
open Erlang.lists

set_option maxHeartbeats 1200000

def StableSplit (d : Dispatcher) (pick : Term → Bool) (valid : Term → Prop) (r : Relation)
    (descending : Bool) (waiting : List Term) (y x cmp rest run runs out : Term) : Prop :=
  stableComparator d cmp valid r → Run valid (fun _ _ => True) rest →
    Run valid (if descending then Flip r else r) (.cons y (.cons x run)) →
    Runs valid (if descending then Flip r else r) runs →
    project pick out = stackProjection pick descending true runs ++
      runProjection pick descending (.cons y (.cons x run)) ++ waiting ++ project pick rest

def StableSplitPending (d : Dispatcher) (pick : Term → Bool) (valid : Term → Prop) (r : Relation)
    (descending : Bool) (y x cmp rest run runs saved out : Term) : Prop :=
  valid saved → (if descending then ¬r x saved else r x saved) →
    StableSplit d pick valid r descending (picked pick saved) y x cmp rest run runs out

private theorem keep_gap {r : Relation} (trans : keyTransitive r) {a b c : Term}
    (step : r a b) (outside : ¬r a c) : ¬r b c :=
  fun bad => outside (trans step bad)

private theorem excludes_picked (pick : Term → Bool) (r : Relation) (tied : sameClass pick r)
    {a b : Term} (out : ¬r a b) (chosen : pick b = true) : pick a = false := by
  cases present : pick a
  · rfl
  · exact (out (tied a b present chosen)).elim

private theorem excludes_picked_flip (pick : Term → Bool) (r : Relation) (tied : sameClass pick r)
    {a b : Term} (out : ¬r b a) (chosen : pick b = true) : pick a = false :=
  excludes_picked pick (Flip r) (fun a b ha hb => tied b a hb ha) out chosen

private theorem projection_tail_empty (pick : Term → Bool) {head tail : Term}
    (excluded : project pick (.cons head tail) = []) : project pick tail = [] := by
  rw [project_cons, List.append_eq_nil_iff] at excluded
  exact excluded.2

-- The splitter can postpone one element. Its key is outside the part of the
-- current run that can still take insertions before the next run is opened.
local macro "stable_split" pick:ident tied:ident trans:ident waiting:ident* : tactic => do
  let pendingNames ← if waiting.isEmpty then
    `(tactic| skip)
  else
    `(tactic| intro savedGood savedOrder)
  let saveComparisons ← if waiting.isEmpty then
    `(tactic| skip)
  else
    let saved := waiting[0]!
    `(tactic| (
      try have savedZ := whenTrue $saved z savedGood goodZ (by assumption)
      try have zSaved := whenFalse $saved z savedGood goodZ (by assumption)
      try have notSavedZ := strict $saved z savedGood goodZ (by assumption)))
  let solveSaved ← if waiting.isEmpty then
    `(tactic| skip)
  else
    `(tactic| (
      try first
      | have keepSaved := excludes_picked _ _ $tied notSavedZ chosen
      | have keepSaved := excludes_picked_flip _ _ $tied (keep_gap transitive xZ savedOrder) chosen
      | have keepSaved := excludes_picked_flip _ _ $tied (keep_gap transitive (transitive heads yZ) savedOrder) chosen
      | have keepSaved := excludes_picked _ _ $tied (keep_gap transitive savedOrder notXZ) chosen
      | have keepSaved := excludes_picked _ _ $tied (keep_gap transitive (transitive heads savedOrder) notYZ) chosen))
  `(tactic| (
    intro first next firstIH nextIH y x cmp rest run runs $waiting* out evaluated
    $pendingNames
    intro obeys unread current completed
    simp only [Bool.true_eq, Bool.false_eq_true, ite_true, ite_false] at current completed
    dsimp only at evaluated
    have goodY := current.1
    have goodX := current.2.1.1
    have heads := current.2.2
    simp only [edge, Flip, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false] at heads
    have whenTrue := fun a b ga gb => (obeys.1 a b ga gb).1
    have whenFalse := fun a b ga gb => (obeys.1 a b ga gb).2
    have strict := obeys.2
    have transitive := $trans
    split at evaluated
    case' h_1 => rename_i z tail
    repeat' (first
      | (rw [Lynx.Except.bind_eq_ok] at evaluated
         obtain ⟨comparison, decided, evaluated⟩ := evaluated)
      | rw [empty_run_guard] at evaluated
      | split at evaluated
      | contradiction)
    all_goals try subst_vars
    all_goals first
      | (have stable := (passes_stable _ $pick _ _ $tied $trans).1 _ _ _ _ _ evaluated obeys
           (runs_cons current completed) (runs_nil _ _) (Or.inr rfl)
         simpa [passProjection, reverseStackFor, ascendingPass, stackProjection, runProjection, List.append_assoc] using stable)
      | (have stable := (passes_stable _ $pick _ _ $tied $trans).2 _ _ _ _ _ evaluated obeys
           (runs_cons current completed) (runs_nil _ _) (Or.inl rfl)
         simpa [passProjection, reverseStackFor, ascendingPass, stackProjection, runProjection, List.append_assoc] using stable)
      | (have stable := (passes_stable _ $pick _ _ $tied $trans).1 _ _ _ _ _ evaluated obeys
           (runs_cons (ready_cons savedGood (ready_nil _ _) trivial) (runs_cons current completed))
           (runs_nil _ _) (Or.inr rfl)
         simpa [passProjection, reverseStackFor, ascendingPass, stackProjection, runProjection, project_cons, List.append_assoc] using stable)
      | (have stable := (passes_stable _ $pick _ _ $tied $trans).2 _ _ _ _ _ evaluated obeys
           (runs_cons (ready_cons savedGood (ready_nil _ _) trivial) (runs_cons current completed))
           (runs_nil _ _) (Or.inl rfl)
         simpa [passProjection, reverseStackFor, ascendingPass, stackProjection, runProjection, project_cons, List.append_assoc] using stable)
      | skip
    all_goals
      first
      | (have goodZ := unread.1
         have restReady := unread.2.1
         have runTail := current.2.1
         have runRest := runTail.2.1
         try have yZ := whenTrue y z goodY goodZ (by assumption)
         try have zY := whenFalse y z goodY goodZ (by assumption)
         try have notYZ := strict y z goodY goodZ (by assumption)
         try have xZ := whenTrue x z goodX goodZ (by assumption)
         try have zX := whenFalse x z goodX goodZ (by assumption)
         try have notXZ := strict x z goodX goodZ (by assumption)
         $saveComparisons
         first
         | have projected := firstIH _ _ _ _ _ _ _ evaluated obeys restReady ?_ ?_
         | have projected := nextIH _ _ _ _ _ _ _ _ evaluated goodZ ?_ obeys restReady ?_ ?_
         | have projected := nextIH _ _ _ _ _ _ _ _ evaluated savedGood ?_ obeys restReady ?_ ?_)
      | skip
    all_goals try simp only [Bool.true_eq, Bool.false_eq_true, ite_true, ite_false]
    all_goals first
      | exact current
      | exact completed
      | exact runs_cons current completed
      | (guard_target = Run _ _ _
         repeat' first
          | exact runTail
          | exact runRest
          | exact ready_nil _ _
          | apply ready_cons
          | exact goodY
          | exact goodX
          | exact goodZ
          | exact savedGood
          | change True; trivial
          | exact heads
          | (simp only [edge, Flip, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false]
             solve_by_elim))
      | exact notXZ
      | exact xZ
      | exact keep_gap transitive heads savedOrder
      | exact keep_gap transitive xZ savedOrder
      | exact transitive heads savedOrder
      | exact transitive zX savedOrder
      | skip
    all_goals
      first
      | simpa [stackProjection, runProjection, project_cons, List.reverse_append, List.append_assoc] using projected
      | (rw [projected]
         simp only [stackProjection, runProjection, project_cons, project_nil, List.reverse_append,
           List.reverse_nil, reverse_picked, List.append_assoc, List.nil_append, List.append_nil,
           Bool.true_eq, Bool.false_eq_true, ite_true, ite_false])
      | skip
    all_goals
      first
      | (cases chosen : $pick z
         · simp [picked, chosen]
         · try have keepY := excludes_picked _ _ $tied notYZ chosen
           try have keepX := excludes_picked _ _ $tied notXZ chosen
           try have absent := projection_tail_empty _ (class_absent _ _ _ $tied $trans notXZ chosen runTail)
           try have absent := projection_tail_empty _ (projection_tail_empty _
             (class_absent _ _ _ $tied $trans notYZ chosen current))
           try have keepX : $pick x = false := excludes_picked _ _ $tied (keep_gap transitive heads notYZ) chosen
           $solveSaved
           simp_all only [picked, chosen, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false,
             List.nil_append, List.append_nil])
      | skip))

private theorem split_ascending_stable (d : Dispatcher) (pick : Term → Bool) (valid : Term → Prop) (r : Relation)
    (tied : sameClass pick r) (trans : keyTransitive r) :
    (∀ y x cmp rest run runs out, «fsplit_1/6» d y x cmp rest run runs = .ok out →
      StableSplit d pick valid r true [] y x cmp rest run runs out) ∧
    (∀ y x cmp rest run runs saved out, «fsplit_1_1/7» d y x cmp rest run runs saved = .ok out →
      StableSplitPending d pick valid r true y x cmp rest run runs saved out) := by
  apply «fsplit_1/6».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ y x cmp rest run runs out, f y x cmp rest run runs = .ok out →
      StableSplit d pick valid r true [] y x cmp rest run runs out)
    (motive_2 := fun f => ∀ y x cmp rest run runs saved out, f y x cmp rest run runs saved = .ok out →
      StableSplitPending d pick valid r true y x cmp rest run runs saved out)
  · exact Lynx.Except.admissible_returns6 (StableSplit d pick valid r true [])
  · exact Lynx.Except.admissible_returns7 (StableSplitPending d pick valid r true)
  · stable_split pick tied trans
  · stable_split pick tied trans saved

private theorem split_descending_stable (d : Dispatcher) (pick : Term → Bool) (valid : Term → Prop) (r : Relation)
    (tied : sameClass pick r) (trans : keyTransitive r) :
    (∀ y x cmp rest run runs out, «fsplit_2/6» d y x cmp rest run runs = .ok out →
      StableSplit d pick valid r false [] y x cmp rest run runs out) ∧
    (∀ y x cmp rest run runs saved out, «fsplit_2_1/7» d y x cmp rest run runs saved = .ok out →
      StableSplitPending d pick valid r false y x cmp rest run runs saved out) := by
  apply «fsplit_2/6».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ y x cmp rest run runs out, f y x cmp rest run runs = .ok out →
      StableSplit d pick valid r false [] y x cmp rest run runs out)
    (motive_2 := fun f => ∀ y x cmp rest run runs saved out, f y x cmp rest run runs saved = .ok out →
      StableSplitPending d pick valid r false y x cmp rest run runs saved out)
  · exact Lynx.Except.admissible_returns6 (StableSplit d pick valid r false [])
  · exact Lynx.Except.admissible_returns7 (StableSplitPending d pick valid r false)
  · stable_split pick tied trans
  · stable_split pick tied trans saved

/-- A successful OTP sort preserves order in every equivalence class of a
consistent comparator. The list and its key classes have no size bound. -/
theorem otp_sort_preserves_tie_order (d : Dispatcher) (cmp input out : Term)
    (valid : Term → Prop) (r : Relation) (pick : Term → Bool)
    (obeys : stableComparator d cmp valid r) (trans : keyTransitive r) (tied : sameClass pick r)
    (items : Run valid (fun _ _ => True) input)
    (evaluated : «sort/2» d cmp input = .ok out) : project pick out = project pick input := by
  cases input
  case' cons head tail => cases tail
  all_goals
    unfold «sort/2» at evaluated
    dsimp only at evaluated
    try simp only [Lynx.Except.guard_wf] at evaluated
    repeat' (first
      | (rw [Lynx.Except.bind_eq_ok] at evaluated
         obtain ⟨comparison, decided, evaluated⟩ := evaluated)
      | split at evaluated
      | contradiction)
  all_goals try subst_vars
  all_goals first
    | (change Except.ok _ = Except.ok _ at evaluated
       cases evaluated
       rfl)
    | (have order := (obeys.1 _ _ items.1 items.2.1.1).1 (by assumption)
       have run := ready_cons items.2.1.1 (ready_cons items.1 (ready_nil valid (Flip r)) trivial) order
       have stable := (split_ascending_stable d pick valid r tied trans).1 _ _ _ _ _ _ _
         evaluated obeys items.2.1.2.1 run (runs_nil _ _)
       simpa [stackProjection, runProjection, project_cons, List.reverse_append, List.append_assoc] using stable)
    | (have order := (obeys.1 _ _ items.1 items.2.1.1).2 (by assumption)
       have strict := obeys.2 _ _ items.1 items.2.1.1 (by assumption)
       have run := ready_cons items.2.1.1 (ready_cons items.1 (ready_nil valid r) trivial) order
       have stable := (split_descending_stable d pick valid r tied trans).1 _ _ _ _ _ _ _
         evaluated obeys items.2.1.2.1 run (runs_nil _ _)
       rw [stable]
       simp only [stackProjection, runProjection, Bool.false_eq_true, ite_false, project_cons,
         project_nil, List.nil_append, List.append_nil, ← List.append_assoc]
       rw [commute_distinct pick r tied strict])

theorem project_list (pick : Term → Bool) (items : List Term) :
    project pick (Term.list items) = items.filter pick := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    cases h : pick head <;> simp [Term.list, project_cons, picked, h, ih]

theorem otp_sort_stable (d : Dispatcher) (cmp : Term) (input output : List Term)
    (valid : Term → Prop) (r : Relation) (pick : Term → Bool)
    (obeys : stableComparator d cmp valid r) (trans : keyTransitive r) (tied : sameClass pick r)
    (items : ∀ item ∈ input, valid item)
    (evaluated : «sort/2» d cmp (Term.list input) = .ok (Term.list output)) :
    output.filter pick = input.filter pick := by
  simpa only [project_list] using otp_sort_preserves_tie_order d cmp _ _ valid r pick obeys trans tied
    (run_of_list valid input items) evaluated

def tiedTo (order : Relation) [DecidableRel order] (pivot item : Term) : Bool :=
  decide (order item pivot ∧ order pivot item)

theorem otp_sort_stable_ordered_permutation (d : Dispatcher) (cmp : Term) (input : List Term)
    (output : Term) (valid : Term → Prop) (order : Relation) [DecidableRel order]
    (obeys : stableComparator d cmp valid order) (trans : keyTransitive order)
    (items : ∀ item ∈ input, valid item)
    (evaluated : «sort/2» d cmp (Term.list input) = .ok output) :
    ∃ sorted : List Term, output = Term.list sorted ∧ sorted.Perm input ∧ sorted.Pairwise order ∧
      ∀ pivot, sorted.filter (tiedTo order pivot) = input.filter (tiedTo order pivot) := by
  obtain ⟨sorted, shape, permutation, ordered⟩ :=
    otp_sort_orders_and_preserves d cmp input output valid order items
      (fun _ _ _ first second => trans first second) obeys.1 evaluated
  refine ⟨sorted, shape, permutation, ordered, ?_⟩
  intro pivot
  apply otp_sort_stable d cmp input sorted valid order (tiedTo order pivot) obeys trans _ items (shape ▸ evaluated)
  intro left right leftTie rightTie
  exact trans (of_decide_eq_true leftTie).1 (of_decide_eq_true rightTie).2

end Elixir.BeamJQ.IEEEPathOrderLawsTest.Fallback
