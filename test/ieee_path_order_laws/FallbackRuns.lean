module

public import Erlang.lists

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest.Fallback

open Lynx (Dispatcher Term)
open Erlang.lists

abbrev Relation := Term → Term → Prop
abbrev Flip (r : Relation) : Relation := fun a b => r b a

-- Compare the current heads of two Erlang lists. An empty side has no
-- boundary to check.
def edge (r : Relation) : Term → Term → Prop
  | .cons a _, .cons b _ => r a b
  | _, _ => True

-- A proper Erlang list with valid elements in adjacent order.
def Run (valid : Term → Prop) (r : Relation) : Term → Prop
  | .nil => True
  | .cons head tail => valid head ∧ Run valid r tail ∧ edge r (.cons head .nil) tail
  | _ => False

def respects (dispatch : Dispatcher) (cmp : Term) (valid : Term → Prop) (r : Relation) : Prop :=
  ∀ a b, valid a → valid b →
    (dispatch.pure cmp #[a, b] = .ok Term.true → r a b) ∧
    (dispatch.pure cmp #[a, b] = .ok Term.false → r b a)

private theorem reverse_run (valid : Term → Prop) (r : Relation) (input acc out : Term)
    (ordered : Run valid r input) (accOrdered : Run valid (Flip r) acc) (boundary : edge r acc input)
    (evaluated : «reverse/2» input acc = .ok out) : Run valid (Flip r) out := by
  cases input <;> simp only [Run] at ordered
  · simp only [«reverse/2», Except.ok.injEq] at evaluated
    rwa [← evaluated]
  · rename_i head tail
    have joined : edge (Flip r) (.cons head .nil) acc := by
      cases acc <;> exact boundary
    exact reverse_run valid r tail (.cons head acc) out ordered.2.1
      ⟨ordered.1, accOrdered, joined⟩ (by cases tail <;> exact ordered.2.2) (by simpa only [«reverse/2»] using evaluated)
  all_goals contradiction

private def Merge (valid : Term → Prop) (r : Relation) (left right acc out : Term) : Prop :=
  Run valid r left → Run valid r right → Run valid (Flip r) acc →
    edge r acc left → edge r acc right → Run valid (Flip r) out

private theorem merge_move (valid : Term → Prop) (r : Relation) {head tail other otherTail acc out : Term}
    (take : r head other)
    (next : Merge valid r tail (.cons other otherTail) (.cons head acc) out) :
    Merge valid r (.cons head tail) (.cons other otherTail) acc out := by
  intro left right ordered boundary _
  have joined : edge (Flip r) (.cons head .nil) acc := by cases acc <;> exact boundary
  exact next left.2.1 right ⟨left.1, ordered, joined⟩ (by cases tail <;> exact left.2.2) take

private theorem merge_swap (valid : Term → Prop) (r : Relation) {left right acc out : Term}
    (merged : Merge valid r left right acc out) : Merge valid r right left acc out :=
  fun a b accOrder first second => merged b a accOrder second first

private theorem merge_end (valid : Term → Prop) (r : Relation) (remaining acc out : Term)
    (evaluated : «reverse/2» remaining acc = .ok out) : Merge valid r .nil remaining acc out :=
  fun _ ordered accOrdered _ boundary => reverse_run valid r remaining acc out ordered accOrdered boundary evaluated

private def MergeLeft (dispatch : Dispatcher) (valid : Term → Prop) (compare order : Relation)
    (left rightHead cmp rightTail acc out : Term) : Prop :=
  respects dispatch cmp valid compare → Merge valid order left (.cons rightHead rightTail) acc out

private def MergeRight (dispatch : Dispatcher) (valid : Term → Prop) (compare order : Relation)
    (leftHead leftTail cmp right acc out : Term) : Prop :=
  respects dispatch cmp valid compare → Merge valid order (.cons leftHead leftTail) right acc out

private theorem merge_take_left (valid : Term → Prop) (r : Relation)
    {head tail other otherTail acc out : Term}
    (choose : valid head → valid other → r head other)
    (next : Merge valid r tail (.cons other otherTail) (.cons head acc) out) :
    Merge valid r (.cons head tail) (.cons other otherTail) acc out :=
  fun left right => merge_move valid r (choose left.1 right.1) next left right

private theorem merge_take_right (valid : Term → Prop) (r : Relation)
    {head tail other otherTail acc out : Term}
    (choose : valid other → valid head → r other head)
    (next : Merge valid r (.cons head tail) otherTail (.cons other acc) out) :
    Merge valid r (.cons head tail) (.cons other otherTail) acc out :=
  merge_swap valid r (merge_take_left valid r choose (merge_swap valid r next))

-- Each step moves one head to the reversed accumulator. The same invariant
-- applies to both orientations and both translated entry points.
local macro "merge_case" : tactic =>
  `(tactic| (
    intro stepLeft stepRight leftIH rightIH first second cmp fourth acc out evaluated obeys;
    dsimp only at evaluated
    split at evaluated
    all_goals try contradiction
    all_goals first
      | exact merge_end _ _ _ _ _ evaluated
      | exact merge_swap _ _ (merge_end _ _ _ _ _ evaluated)
      | skip
    all_goals
      obtain ⟨chosen, decided, rest⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
      split at rest
      all_goals try contradiction
      all_goals try subst chosen
    all_goals
      first
      | refine merge_take_left _ _ ?_ (leftIH _ _ _ _ _ _ rest obeys)
        intro goodLeft goodRight
        first
        | exact (obeys _ _ goodLeft goodRight).1 decided
        | exact (obeys _ _ goodLeft goodRight).2 decided
      | refine merge_take_right _ _ ?_ (rightIH _ _ _ _ _ _ rest obeys)
        intro goodRight goodLeft
        first
        | exact (obeys _ _ goodLeft goodRight).1 decided
        | exact (obeys _ _ goodLeft goodRight).2 decided))

private theorem forward_merge (dispatch : Dispatcher) (valid : Term → Prop) (r : Relation) :
    (∀ a b cmp c acc out, «fmerge2_1/5» dispatch a b cmp c acc = .ok out →
      MergeLeft dispatch valid r r a b cmp c acc out) ∧
    (∀ a b cmp c acc out, «fmerge2_2/5» dispatch a b cmp c acc = .ok out →
      MergeRight dispatch valid r r a b cmp c acc out) := by
  apply «fmerge2_1/5».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ a b cmp c acc out, f a b cmp c acc = .ok out →
      MergeLeft dispatch valid r r a b cmp c acc out)
    (motive_2 := fun f => ∀ a b cmp c acc out, f a b cmp c acc = .ok out →
      MergeRight dispatch valid r r a b cmp c acc out)
  · exact Lynx.Except.admissible_returns5 (MergeLeft dispatch valid r r)
  · exact Lynx.Except.admissible_returns5 (MergeRight dispatch valid r r)
  · merge_case
  · merge_case

private theorem backward_merge (dispatch : Dispatcher) (valid : Term → Prop) (r : Relation) :
    (∀ a b cmp c acc out, «rfmerge2_1/5» dispatch a b cmp c acc = .ok out →
      MergeLeft dispatch valid r (Flip r) a b cmp c acc out) ∧
    (∀ a b cmp c acc out, «rfmerge2_2/5» dispatch a b cmp c acc = .ok out →
      MergeRight dispatch valid r (Flip r) a b cmp c acc out) := by
  apply «rfmerge2_1/5».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ a b cmp c acc out, f a b cmp c acc = .ok out →
      MergeLeft dispatch valid r (Flip r) a b cmp c acc out)
    (motive_2 := fun f => ∀ a b cmp c acc out, f a b cmp c acc = .ok out →
      MergeRight dispatch valid r (Flip r) a b cmp c acc out)
  · exact Lynx.Except.admissible_returns5 (MergeLeft dispatch valid r (Flip r))
  · exact Lynx.Except.admissible_returns5 (MergeRight dispatch valid r (Flip r))
  · merge_case
  · merge_case

def Runs (valid : Term → Prop) (r : Relation) : Term → Prop :=
  Run (Run valid r) (fun _ _ => True)

theorem runs_cons {valid : Term → Prop} {r : Relation} {head tail : Term}
    (first : Run valid r head) (rest : Runs valid r tail) :
    Runs valid r (.cons head tail) :=
  ⟨first, rest, by cases tail <;> trivial⟩

theorem runs_nil (valid : Term → Prop) (r : Relation) : Runs valid r .nil := trivial

def MergePass (dispatch : Dispatcher) (valid : Term → Prop) (compare order : Relation)
    (runs acc cmp _ out : Term) : Prop :=
  respects dispatch cmp valid compare → Runs valid order runs → Runs valid (Flip order) acc →
    Run valid compare out

local macro "pass_case" : tactic =>
  `(tactic| (
    intro forward backward forwardIH backwardIH runs acc cmp orientation out evaluated obeys ready collected;
    dsimp only at evaluated
    split at evaluated
    all_goals try contradiction
    all_goals first
      | change Except.ok _ = Except.ok _ at evaluated
        cases evaluated
        exact ready.1
      | exact forwardIH _ _ _ _ _ evaluated obeys collected (runs_nil _ _)
      | exact backwardIH _ _ _ _ _ evaluated obeys collected (runs_nil _ _)
      | skip
    all_goals
      obtain ⟨merged, applied, remaining⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
      first
      | have ordered := (forward_merge _ _ _).1 _ _ _ _ _ _ applied obeys
        apply forwardIH _ _ _ _ _ remaining obeys ready.2.1.2.1
        exact runs_cons (ordered (by first | exact ready.1 | exact ready.2.1.1)
          (by first | exact ready.2.1.1 | exact ready.1) trivial trivial trivial) collected
      | have ordered := (backward_merge _ _ _).1 _ _ _ _ _ _ applied obeys
        apply backwardIH _ _ _ _ _ remaining obeys ready.2.1.2.1
        exact runs_cons (ordered (by first | exact ready.1 | exact ready.2.1.1)
          (by first | exact ready.2.1.1 | exact ready.1) trivial trivial trivial) collected
      | have ordered := reverse_run _ _ _ Term.nil _ ready.1 trivial trivial applied
        first
        | exact forwardIH _ _ _ _ _ remaining obeys (runs_cons ordered collected) (runs_nil _ _)
        | exact backwardIH _ _ _ _ _ remaining obeys (runs_cons ordered collected) (runs_nil _ _)))

theorem merge_passes (dispatch : Dispatcher) (valid : Term → Prop) (r : Relation) :
    (∀ runs acc cmp orientation out, «fmergel/4» dispatch runs acc cmp orientation = .ok out →
      MergePass dispatch valid r r runs acc cmp orientation out) ∧
    (∀ runs acc cmp orientation out, «rfmergel/4» dispatch runs acc cmp orientation = .ok out →
      MergePass dispatch valid r (Flip r) runs acc cmp orientation out) := by
  apply «fmergel/4».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ runs acc cmp orientation out, f runs acc cmp orientation = .ok out →
      MergePass dispatch valid r r runs acc cmp orientation out)
    (motive_2 := fun f => ∀ runs acc cmp orientation out, f runs acc cmp orientation = .ok out →
      MergePass dispatch valid r (Flip r) runs acc cmp orientation out)
  · exact Lynx.Except.admissible_returns4 (MergePass dispatch valid r r)
  · exact Lynx.Except.admissible_returns4 (MergePass dispatch valid r (Flip r))
  · pass_case
  · pass_case

end Elixir.BeamJQ.IEEEPathOrderLawsTest.Fallback
