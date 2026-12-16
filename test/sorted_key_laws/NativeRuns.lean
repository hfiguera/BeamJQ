module

public import NativeMergeOrder

@[expose] public section

namespace Elixir.BeamJQ.ObjectLawsTest

open Lynx (Term Exception)
open Erlang.erlang Erlang.beamjq_otp_lists
open Erlang.lists («reverse/2»)

set_option maxHeartbeats 1600000

def runs (r : Relation) : Term → Prop
  | .nil => True
  | .cons head tail => run r head ∧ runs r tail
  | _ => False

theorem ready_from_empty (r : Relation) (input : Term) (ordered : run r input) : ready r .nil input :=
  ⟨ordered, by cases input <;> trivial⟩

theorem reverse_runs (r : Relation) (input acc out : Term)
    (ordered : runs r input) (accOrdered : runs r acc)
    (evaluated : «reverse/2» input acc = .ok out) : runs r out := by
  cases input <;> simp only [runs] at ordered
  case nil =>
    simp only [«reverse/2», Except.ok.injEq] at evaluated
    rwa [← evaluated]
  case cons head tail =>
    exact reverse_runs r tail (.cons head acc) out ordered.2 ⟨ordered.1, accOrdered⟩
      (by simpa only [«reverse/2»] using evaluated)
  all_goals exact ordered.elim

def forwardPass (input acc out : Term) : Prop :=
  runs before input → runs (Flip before) acc → run before out

def reversePass (input acc out : Term) : Prop :=
  runs (Flip before) input → runs before acc → run before out

private theorem append_run (r : Relation) (head tail : Term) (hasHead : run r head) (hasTail : runs r tail) :
    runs r (.cons head tail) := ⟨hasHead, hasTail⟩

theorem merge_passes_order :
    (∀ input acc out, «mergel/2» input acc = .ok out → forwardPass input acc out) ∧
    (∀ input acc out, «rmergel/2» input acc = .ok out → reversePass input acc out) := by
  apply «mergel/2».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ input acc out, f input acc = .ok out → forwardPass input acc out)
    (motive_2 := fun f => ∀ input acc out, f input acc = .ok out → reversePass input acc out)
  · exact Lynx.Except.admissible_returns2 forwardPass
  · exact Lynx.Except.admissible_returns2 reversePass
  all_goals
    intro mergeForward mergeReverse forwardIH reverseIH input acc out evaluated pending accumulated
    dsimp only at evaluated
    split at evaluated
    all_goals try subst_vars
    all_goals
      first
      | (change Except.ok _ = Except.ok _ at evaluated
         have same := Except.ok.inj evaluated
         subst out
         first | trivial | exact pending.1)
      | (obtain ⟨reversed, step, evaluated⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
         have madeRun := reverse_run before _ .nil reversed trivial (ready_from_empty before _ pending.1) step
         exact reverseIH _ _ _ evaluated (append_run _ _ _ madeRun accumulated) trivial)
      | (obtain ⟨reversed, step, evaluated⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
         have madeRun := reverse_run (Flip before) _ .nil reversed trivial
           (ready_from_empty (Flip before) _ pending.1) step
         exact forwardIH _ _ _ evaluated (append_run _ _ _ madeRun accumulated) trivial)
      | (obtain ⟨merged, step, evaluated⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
         have madeRun := by
           first
           | exact merge_two_ascending.1 _ _ _ _ _ step trivial
               (ready_from_empty _ _ pending.1) (ready_from_empty _ _ pending.2.1) (ready_empty _ _)
           | exact merge_two_descending.1 _ _ _ _ _ step trivial
               (ready_from_empty _ _ pending.2.1) (ready_from_empty _ _ pending.1) (ready_empty _ _)
           | exact merge_three_ascending.1 _ _ _ _ _ _ _ step trivial
               (ready_from_empty _ _ pending.1) (ready_from_empty _ _ pending.2.1) (ready_from_empty _ _ pending.2.2.1)
           | exact merge_three_descending.1 _ _ _ _ _ _ _ step trivial
               (ready_from_empty _ _ pending.2.2.1) (ready_from_empty _ _ pending.2.1) (ready_from_empty _ _ pending.1)
         first
         | exact forwardIH _ _ _ evaluated pending.2.2.2 (append_run _ _ _ madeRun accumulated)
         | exact reverseIH _ _ _ evaluated pending.2.2.2 (append_run _ _ _ madeRun accumulated)
         | exact forwardIH _ _ _ evaluated (append_run _ _ _ madeRun accumulated) trivial
         | exact reverseIH _ _ _ evaluated (append_run _ _ _ madeRun accumulated) trivial)
      | exact forwardIH _ _ _ evaluated accumulated trivial
      | exact reverseIH _ _ _ evaluated accumulated trivial
      | exact forwardIH _ _ _ evaluated pending.2 accumulated
      | exact forwardIH _ _ _ evaluated ⟨pending.1, pending.2.2⟩ accumulated
      | exact forwardIH _ _ _ evaluated ⟨pending.1, pending.2.1, pending.2.2.2⟩ accumulated
      | contradiction

end Elixir.BeamJQ.ObjectLawsTest
