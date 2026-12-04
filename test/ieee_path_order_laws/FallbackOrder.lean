module

public import FallbackRuns
public import Preservation

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest.Fallback

open Lynx (Dispatcher Term)
open Erlang.lists

private def Pending (valid : Term → Prop) : Term → Prop := Run valid (fun _ _ => True)

private def SplitRun (d : Dispatcher) (valid : Term → Prop) (r saved : Relation)
    (y x cmp rest run runs out : Term) : Prop :=
  respects d cmp valid r → Pending valid rest → Run valid saved (.cons y (.cons x run)) →
    Runs valid saved runs → Run valid r out

private def SplitNext (d : Dispatcher) (valid : Term → Prop) (r saved : Relation)
    (y x cmp rest run runs pending out : Term) : Prop :=
  valid pending → SplitRun d valid r saved y x cmp rest run runs out

private theorem ready_cons {valid : Term → Prop} {r : Relation} {head tail : Term}
    (element : valid head) (following : Run valid r tail) (boundary : edge r (.cons head .nil) tail) :
    Run valid r (.cons head tail) :=
  ⟨element, following, boundary⟩

private theorem ready_nil (valid : Term → Prop) (r : Relation) : Run valid r .nil := trivial

-- The ascending splitter stores each completed run in descending order,
-- and conversely for the descending splitter. Track the two current heads
-- and a possible pending element until they form a new run.
local macro "split_case" marker:ident* : tactic => do
  let introPending ← if marker.isEmpty then `(tactic| skip) else `(tactic| intro waitingGood)
  `(tactic| (
    intro stepFirst stepNext firstIH nextIH y x cmp rest run runs $marker* out evaluated
    $introPending
    intro obeys stillPending current completed
    dsimp only at evaluated
    have goodY := current.1
    have goodX := current.2.1.1
    have currentTail := current.2.1
    have savedTail := currentTail.2.1
    have heads := current.2.2
    simp only [edge, Flip] at heads
    have whenTrue := fun a b ga gb => (obeys a b ga gb).1
    have whenFalse := fun a b ga gb => (obeys a b ga gb).2
    repeat' (first
      | (rw [Lynx.Except.bind_eq_ok] at evaluated
         obtain ⟨comparison, computed, evaluated⟩ := evaluated)
      | rw [empty_run_guard] at evaluated
      | split at evaluated
      | contradiction)
    all_goals try subst_vars
    all_goals
      first
      | exact (merge_passes _ _ _).1 _ _ _ _ _ evaluated obeys
          (runs_cons current completed) (runs_nil _ _)
      | exact (merge_passes _ _ _).2 _ _ _ _ _ evaluated obeys
          (runs_cons current completed) (runs_nil _ _)
      | exact (merge_passes _ _ _).1 _ _ _ _ _ evaluated obeys
          (runs_cons (ready_cons waitingGood (ready_nil _ _) trivial) (runs_cons current completed)) (runs_nil _ _)
      | exact (merge_passes _ _ _).2 _ _ _ _ _ evaluated obeys
          (runs_cons (ready_cons waitingGood (ready_nil _ _) trivial) (runs_cons current completed)) (runs_nil _ _)
      | skip
    all_goals
      have goodNext := stillPending.1
      have pendingTail := stillPending.2.1
      first
      | refine firstIH _ _ _ _ _ _ _ evaluated obeys pendingTail ?_ ?_
      | refine nextIH _ _ _ _ _ _ _ _ evaluated goodNext obeys pendingTail ?_ ?_
      | refine nextIH _ _ _ _ _ _ _ _ evaluated waitingGood obeys pendingTail ?_ ?_
    all_goals
      first
      | exact completed
      | exact runs_cons current completed
      | exact current
      | (repeat' first
          | exact currentTail
          | exact savedTail
          | exact ready_nil _ _
          | apply ready_cons
          | exact goodY
          | exact goodX
          | exact goodNext
          | exact waitingGood
          | change True; trivial
          | exact heads
          | (simp only [edge, Flip]
             first
             | exact whenTrue _ _ (by assumption) (by assumption) (by assumption)
             | exact whenFalse _ _ (by assumption) (by assumption) (by assumption)
             | assumption))))

private theorem split_ascending (d : Dispatcher) (valid : Term → Prop) (r : Relation) :
    (∀ y x cmp rest run runs out, «fsplit_1/6» d y x cmp rest run runs = .ok out →
      SplitRun d valid r (Flip r) y x cmp rest run runs out) ∧
    (∀ y x cmp rest run runs pending out, «fsplit_1_1/7» d y x cmp rest run runs pending = .ok out →
      SplitNext d valid r (Flip r) y x cmp rest run runs pending out) := by
  apply «fsplit_1/6».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ y x cmp rest run runs out, f y x cmp rest run runs = .ok out →
      SplitRun d valid r (Flip r) y x cmp rest run runs out)
    (motive_2 := fun f => ∀ y x cmp rest run runs pending out,
      f y x cmp rest run runs pending = .ok out → SplitNext d valid r (Flip r) y x cmp rest run runs pending out)
  · exact Lynx.Except.admissible_returns6 (SplitRun d valid r (Flip r))
  · exact Lynx.Except.admissible_returns7 (SplitNext d valid r (Flip r))
  · split_case
  · split_case pending

private theorem split_descending (d : Dispatcher) (valid : Term → Prop) (r : Relation) :
    (∀ y x cmp rest run runs out, «fsplit_2/6» d y x cmp rest run runs = .ok out →
      SplitRun d valid r r y x cmp rest run runs out) ∧
    (∀ y x cmp rest run runs pending out, «fsplit_2_1/7» d y x cmp rest run runs pending = .ok out →
      SplitNext d valid r r y x cmp rest run runs pending out) := by
  apply «fsplit_2/6».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ y x cmp rest run runs out, f y x cmp rest run runs = .ok out →
      SplitRun d valid r r y x cmp rest run runs out)
    (motive_2 := fun f => ∀ y x cmp rest run runs pending out,
      f y x cmp rest run runs pending = .ok out → SplitNext d valid r r y x cmp rest run runs pending out)
  · exact Lynx.Except.admissible_returns6 (SplitRun d valid r r)
  · exact Lynx.Except.admissible_returns7 (SplitNext d valid r r)
  · split_case
  · split_case pending

/-- Every successful OTP sort orders this projection, even if the
comparator makes arbitrary choices between elements at the same key. -/
theorem orders_successful_sort (d : Dispatcher) (cmp input out : Term) (valid : Term → Prop) (r : Relation)
    (obeys : respects d cmp valid r) (items : Run valid (fun _ _ => True) input)
    (evaluated : «sort/2» d cmp input = .ok out) : Run valid r out := by
  cases input
  case' cons head tail => cases tail
  all_goals
    unfold «sort/2» at evaluated
    dsimp only at evaluated
    try simp only [Lynx.Except.guard_wf] at evaluated
    repeat' (first
      | (rw [Lynx.Except.bind_eq_ok] at evaluated
         obtain ⟨comparison, computed, evaluated⟩ := evaluated)
      | split at evaluated
      | contradiction)
  all_goals try subst_vars
  all_goals
    first
    | (change Except.ok _ = Except.ok _ at evaluated
       cases evaluated
       first
       | exact ready_nil _ _
       | exact ready_cons items.1 (ready_nil _ _) trivial)
    | (refine (split_ascending d valid r).1 _ _ _ _ _ _ _ evaluated obeys items.2.1.2.1 ?_ (runs_nil _ _)
       exact ready_cons items.2.1.1 (ready_cons items.1 (ready_nil _ _) trivial)
         ((obeys _ _ items.1 items.2.1.1).1 (by assumption)))
    | (refine (split_descending d valid r).1 _ _ _ _ _ _ _ evaluated obeys items.2.1.2.1 ?_ (runs_nil _ _)
       exact ready_cons items.2.1.1 (ready_cons items.1 (ready_nil _ _) trivial)
         ((obeys _ _ items.1 items.2.1.1).2 (by assumption)))

theorem run_of_list (valid : Term → Prop) (input : List Term) (items : ∀ item ∈ input, valid item) :
    Run valid (fun _ _ => True) (Term.list input) := by
  induction input with
  | nil => trivial
  | cons head tail ih =>
    exact ready_cons (items head List.mem_cons_self)
      (ih (fun item member => items item (List.mem_cons_of_mem _ member))) (by cases tail <;> trivial)

theorem list_of_run (valid : Term → Prop) (r : Relation)
    (trans : ∀ a b c, r a b → r b c → r a c) (out : Term) (ordered : Run valid r out) :
    ∃ items : List Term, out = Term.list items ∧ items.Pairwise r ∧ (∀ item ∈ items, valid item) := by
  cases out <;> simp only [Run] at ordered
  · exact ⟨[], rfl, .nil, by simp⟩
  · rename_i head tail
    obtain ⟨items, shape, sorted, accepted⟩ := list_of_run valid r trans tail ordered.2.1
    have allLater : ∀ item ∈ items, r head item := by
      cases items with
      | nil => simp
      | cons next rest =>
        have first : r head next := by simpa only [shape, Term.list, edge] using ordered.2.2
        intro item member
        rcases List.mem_cons.mp member with rfl | later
        · exact first
        · exact trans _ _ _ first ((List.pairwise_cons.mp sorted).1 _ later)
    refine ⟨head :: items, by simp only [Term.list, shape], .cons allLater sorted, ?_⟩
    intro item member
    rcases List.mem_cons.mp member with rfl | later
    · exact ordered.1
    · exact accepted item later
  all_goals contradiction

private theorem weight_counts [BEq Term] (value : Term) (items : List Term) :
    weightOf (fun item => if item == value then 1 else 0) (Term.list items) =
      items.count value := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    simp [weightOf, List.count_cons, ih, Nat.add_comm]

theorem otp_sort_permutation (d : Dispatcher) (cmp : Term) (input output : List Term)
    (evaluated : «sort/2» d cmp (Term.list input) = .ok (Term.list output)) :
    output.Perm input := by
  classical
  letI : BEq Term := ⟨fun a b => decide (a = b)⟩
  letI : LawfulBEq Term := {
    eq_of_beq := of_decide_eq_true
    rfl := by intro a; exact of_decide_eq_self_eq_true a }
  apply List.perm_iff_count.mpr
  intro item
  have conserved := list_sort_weight (fun entry => if entry == item then 1 else 0) d cmp _ _ evaluated
  simpa only [weight_counts] using conserved

theorem otp_sort_orders_and_preserves (d : Dispatcher) (cmp : Term) (input : List Term)
    (output : Term) (valid : Term → Prop) (r : Relation) (items : ∀ item ∈ input, valid item)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (compares : respects d cmp valid r)
    (evaluated : «sort/2» d cmp (Term.list input) = .ok output) :
    ∃ sorted : List Term, output = Term.list sorted ∧ sorted.Perm input ∧ sorted.Pairwise r := by
  obtain ⟨sorted, shape, ordered, _⟩ :=
    list_of_run valid r trans output (orders_successful_sort d cmp _ output valid r compares
      (run_of_list valid input items) evaluated)
  exact ⟨sorted, shape, otp_sort_permutation d cmp input sorted (shape ▸ evaluated), ordered⟩

theorem fallback_orders_paths (d : Dispatcher) (input : List Term) (output : Term)
    (valid : Term → Prop) (r : Relation) (items : ∀ item ∈ input, valid item)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (compares : respects d (.function false "Elixir.BeamJQ.PathOrder" "before?" 2 #[]) valid r)
    (fallback : Elixir.BeamJQ.PathOrder.«ordered_values?/1» (Term.list input) = .ok Term.false)
    (evaluated : Elixir.BeamJQ.PathOrder.«sort/1» d (Term.list input) = .ok output) :
    ∃ sorted : List Term, output = Term.list sorted ∧ sorted.Perm input ∧ sorted.Pairwise r := by
  have selected := evaluated
  unfold Elixir.BeamJQ.PathOrder.«sort/1» at selected
  rw [fallback] at selected
  let cmp := Term.function false "Elixir.BeamJQ.PathOrder" "before?" 2 #[]
  change «sort/2» d cmp (Term.list input) = .ok output at selected
  exact otp_sort_orders_and_preserves d cmp input output valid r items trans compares selected

end Elixir.BeamJQ.IEEEPathOrderLawsTest.Fallback
