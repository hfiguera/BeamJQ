module

public import Erlang.beamjq_otp_lists

@[expose] public section

namespace Elixir.BeamJQ.ObjectLawsTest

open Lynx (Term Exception)
open Erlang.erlang Erlang.beamjq_otp_lists
open Erlang.lists («reverse/2»)

abbrev Relation := Term → Term → Prop
abbrev Flip (r : Relation) : Relation := fun a b => r b a

def termOrder (a b : Term) : Ordering := Term.compare (a.fuel b) a b
def before (a b : Term) : Prop := (termOrder a b).isLE

instance (a b : Term) : Decidable (before a b) :=
  inferInstanceAs (Decidable ((termOrder a b).isLE = true))

theorem before_trans {a b c : Term} (ab : before a b) (bc : before b c) : before a c :=
  Term.compare_isLE_trans ab bc

theorem reverse_of_not_before {a b : Term} (negative : ¬before a b) : before b a := by
  have greater : termOrder a b = .gt :=
    Classical.not_not.mp (fun unequal => negative (Ordering.ne_gt_iff_isLE.mp unequal))
  have less := (Term.compare_swap (b) (a)).trans (congrArg Ordering.swap greater)
  unfold before termOrder
  rw [less]
  rfl

theorem guard_before (a b : Term) (yes no : Unit → Except Exception Term) :
    Lynx.Except.guard («=</2» a b) yes no = if before a b then yes () else no () := by
  change Lynx.Except.guard (.ok (if before a b then Term.true else Term.false)) yes no = _
  by_cases accepted : before a b <;> simp [accepted, Term.true, Term.false]

def edge (r : Relation) : Term → Term → Prop
  | .cons a _, .cons b _ => r a b
  | _, _ => True

def run (r : Relation) : Term → Prop
  | .nil => True
  | .cons a tail => run r tail ∧ edge r (.cons a .nil) tail
  | _ => False

def ready (r : Relation) (acc input : Term) : Prop := run r input ∧ edge r acc input

-- An accumulated run is reversed. The current head must come after the
-- accumulator and before the head of each still-pending run.
def merge (r : Relation) (acc a b c out : Term) : Prop :=
  run (Flip r) acc → ready r acc a → ready r acc b → ready r acc c → run (Flip r) out

theorem flip_edge (r : Relation) (acc : Term) (head : Term) :
    edge (Flip r) (.cons head .nil) acc = edge r acc (.cons head .nil) := by
  cases acc <;> rfl

theorem acc_head (r : Relation) (acc head tail : Term) :
    edge r acc (.cons head tail) = edge r acc (.cons head .nil) := by
  cases acc <;> rfl

theorem ready_push (r : Relation) {acc head tail : Term}
    (prior : run (Flip r) acc) (current : ready r acc (.cons head tail)) :
    run (Flip r) (.cons head acc) := by
  exact ⟨prior, (flip_edge r acc head).mpr ((acc_head r acc head tail).mp current.2)⟩

theorem ready_tail (r : Relation) {acc head tail : Term} (current : ready r acc (.cons head tail)) :
    ready r (.cons head acc) tail := by
  refine ⟨current.1.1, ?_⟩
  cases tail <;> exact current.1.2

theorem ready_proceed (r : Relation) {acc head rest other tail : Term}
    (current : ready r acc (.cons other tail)) (boundary : r head other) :
    ready r (.cons head rest) (.cons other tail) :=
  ⟨current.1, boundary⟩

theorem ready_empty (r : Relation) (acc : Term) : ready r acc .nil := ⟨trivial, by cases acc <;> trivial⟩

theorem reverse_run (r : Relation) (input acc out : Term)
    (ordered : run (Flip r) acc) (inputReady : ready r acc input)
    (evaluated : «reverse/2» input acc = .ok out) : run (Flip r) out := by
  cases input <;> simp only [ready, run] at inputReady
  case nil =>
    simp only [«reverse/2», Except.ok.injEq] at evaluated
    rwa [← evaluated]
  case cons head tail =>
    exact reverse_run r tail (.cons head acc) out (ready_push _ ordered inputReady)
      (ready_tail _ inputReady) (by simpa only [«reverse/2»] using evaluated)
  all_goals exact inputReady.1.elim

def twoOrdered (r : Relation) (a h tail acc out : Term) : Prop :=
  merge r acc a (.cons h tail) .nil out

def twoPending (r : Relation) (a h tail acc x out : Term) : Prop :=
  merge r (.cons h acc) (.cons x a) tail .nil out

private theorem merge_finish (r : Relation) (acc input out : Term)
    (evaluated : «reverse/2» input acc = .ok out) :
    run (Flip r) acc → ready r acc input → run (Flip r) out :=
  fun ordered inputReady => reverse_run r input acc out ordered inputReady evaluated

-- Match the recursive call first. Its unchanged inputs keep their proofs,
-- and the consumed head supplies the new accumulator and boundary proofs.
local macro "two_way_order" pending:ident* : tactic =>
  `(tactic| (
    intro step next stepIH nextIH a h tail acc $pending* out evaluated prior left right _
    dsimp only at evaluated
    simp only [guard_before] at evaluated
    repeat' (first
      | split at evaluated
      | contradiction)
    all_goals try simp_all only [Term.cons.injEq, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false]
    all_goals try (exfalso; solve_by_elim)
    all_goals try subst_vars
    all_goals
      first
      | apply stepIH _ _ _ _ _ evaluated
      | apply nextIH _ _ _ _ _ _ evaluated
      | apply merge_finish _ _ _ _ evaluated
    all_goals
      first
      | assumption
      | exact ready_empty _ _
      | exact ready_push _ prior left
      | exact ready_push _ prior right
      | exact ready_tail _ left
      | exact ready_tail _ right
      | (apply ready_proceed _ left; solve_by_elim [reverse_of_not_before, before_trans])
      | (apply ready_proceed _ right; solve_by_elim [reverse_of_not_before, before_trans])))

theorem merge_two_ascending :
    (∀ a h tail acc out, «merge2_1/4» a h tail acc = .ok out → twoOrdered before a h tail acc out) ∧
    (∀ a h tail acc x out, «merge2_2/5» a h tail acc x = .ok out → twoPending before a h tail acc x out) := by
  apply «merge2_1/4».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ a h tail acc out, f a h tail acc = .ok out → twoOrdered before a h tail acc out)
    (motive_2 := fun f => ∀ a h tail acc x out, f a h tail acc x = .ok out → twoPending before a h tail acc x out)
  · exact Lynx.Except.admissible_returns4 (twoOrdered before)
  · exact Lynx.Except.admissible_returns5 (twoPending before)
  · two_way_order
  · two_way_order pending

theorem merge_two_descending :
    (∀ a h tail acc out, «rmerge2_1/4» a h tail acc = .ok out → twoOrdered (Flip before) a h tail acc out) ∧
    (∀ a h tail acc x out, «rmerge2_2/5» a h tail acc x = .ok out → twoPending (Flip before) a h tail acc x out) := by
  apply «rmerge2_1/4».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ a h tail acc out, f a h tail acc = .ok out → twoOrdered (Flip before) a h tail acc out)
    (motive_2 := fun f => ∀ a h tail acc x out, f a h tail acc x = .ok out → twoPending (Flip before) a h tail acc x out)
  · exact Lynx.Except.admissible_returns4 (twoOrdered (Flip before))
  · exact Lynx.Except.admissible_returns5 (twoPending (Flip before))
  · two_way_order
  · two_way_order pending

def threeOrdered (r : Relation) (a acc h b next c out : Term) : Prop :=
  merge r acc a (.cons h b) (.cons next c) out

def threeOther (r : Relation) (a h acc b next c out : Term) : Prop :=
  merge r acc (.cons h a) b (.cons next c) out

def threePending (r : Relation) (firstHead : Bool) (a h b tail acc c out : Term) : Prop :=
  (if firstHead then r h b else r b h) → merge r acc (.cons h a) (.cons b tail) c out

local macro "three_way_order" pending:ident* : tactic => do
  let introSteps ← if pending.isEmpty then
    `(tactic| intro f₁ f₂ f₃ f₄ ih₁ ih₂ ih₃ ih₄)
  else
    `(tactic| intro f₁ f₂ ih₁ ih₂)
  `(tactic| (
    $introSteps
    intro a b c d e f out evaluated $pending* prior left middle right
    dsimp only at evaluated
    simp only [guard_before] at evaluated
    repeat' (first
      | split at evaluated
      | contradiction)
    all_goals try simp_all only [Term.cons.injEq, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false]
    all_goals try (exfalso; solve_by_elim)
    all_goals try subst_vars
    all_goals
      first
      | apply ih₁ _ _ _ _ _ _ _ evaluated
      | apply ih₂ _ _ _ _ _ _ _ evaluated
      | apply ih₃ _ _ _ _ _ _ _ evaluated
      | apply ih₄ _ _ _ _ _ _ _ evaluated
      | apply merge_two_ascending.1 _ _ _ _ _ evaluated
      | apply merge_two_ascending.2 _ _ _ _ _ _ evaluated
      | apply merge_two_descending.1 _ _ _ _ _ evaluated
      | apply merge_two_descending.2 _ _ _ _ _ _ evaluated
    all_goals
      first
      | assumption
      | exact ready_empty _ _
      | exact ready_push _ prior left
      | exact ready_push _ prior middle
      | exact ready_push _ prior right
      | exact ready_tail _ left
      | exact ready_tail _ middle
      | exact ready_tail _ right
      | (apply ready_proceed _ left; solve_by_elim [reverse_of_not_before, before_trans])
      | (apply ready_proceed _ middle; solve_by_elim [reverse_of_not_before, before_trans])
      | (apply ready_proceed _ right; solve_by_elim [reverse_of_not_before, before_trans])
      | solve_by_elim [reverse_of_not_before, before_trans]))

theorem merge_three_ascending :
    (∀ a b c d e f out, «merge3_1/6» a b c d e f = .ok out → threeOrdered before a b c d e f out) ∧
    (∀ a b c d e f out, «merge3_21_3/6» a b c d e f = .ok out → threePending before false a b c d e f out) ∧
    (∀ a b c d e f out, «merge3_2/6» a b c d e f = .ok out → threeOther before a b c d e f out) ∧
    (∀ a b c d e f out, «merge3_12_3/6» a b c d e f = .ok out → threePending before true a b c d e f out) := by
  apply «merge3_1/6».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ a b c d e g out, f a b c d e g = .ok out → threeOrdered before a b c d e g out)
    (motive_2 := fun f => ∀ a b c d e g out, f a b c d e g = .ok out → threePending before false a b c d e g out)
    (motive_3 := fun f => ∀ a b c d e g out, f a b c d e g = .ok out → threeOther before a b c d e g out)
    (motive_4 := fun f => ∀ a b c d e g out, f a b c d e g = .ok out → threePending before true a b c d e g out)
  · exact Lynx.Except.admissible_returns6 (threeOrdered before)
  · exact Lynx.Except.admissible_returns6 (threePending before false)
  · exact Lynx.Except.admissible_returns6 (threeOther before)
  · exact Lynx.Except.admissible_returns6 (threePending before true)
  · three_way_order
  · three_way_order heads
  · three_way_order
  · three_way_order heads

theorem merge_three_descending :
    (∀ a b c d e f out, «rmerge3_1/6» a b c d e f = .ok out → threeOrdered (Flip before) a b c d e f out) ∧
    (∀ a b c d e f out, «rmerge3_21_3/6» a b c d e f = .ok out → threePending (Flip before) true a b c d e f out) ∧
    (∀ a b c d e f out, «rmerge3_2/6» a b c d e f = .ok out → threeOther (Flip before) a b c d e f out) ∧
    (∀ a b c d e f out, «rmerge3_12_3/6» a b c d e f = .ok out → threePending (Flip before) false a b c d e f out) := by
  apply «rmerge3_1/6».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ a b c d e g out, f a b c d e g = .ok out → threeOrdered (Flip before) a b c d e g out)
    (motive_2 := fun f => ∀ a b c d e g out, f a b c d e g = .ok out → threePending (Flip before) true a b c d e g out)
    (motive_3 := fun f => ∀ a b c d e g out, f a b c d e g = .ok out → threeOther (Flip before) a b c d e g out)
    (motive_4 := fun f => ∀ a b c d e g out, f a b c d e g = .ok out → threePending (Flip before) false a b c d e g out)
  · exact Lynx.Except.admissible_returns6 (threeOrdered (Flip before))
  · exact Lynx.Except.admissible_returns6 (threePending (Flip before) true)
  · exact Lynx.Except.admissible_returns6 (threeOther (Flip before))
  · exact Lynx.Except.admissible_returns6 (threePending (Flip before) false)
  · three_way_order
  · three_way_order heads
  · three_way_order
  · three_way_order heads

end Elixir.BeamJQ.ObjectLawsTest
