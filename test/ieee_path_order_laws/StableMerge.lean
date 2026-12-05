module

public import FallbackRuns
import all FallbackRuns

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest.Fallback

open Lynx (Dispatcher Term)
open Erlang.lists

def project (pick : Term → Bool) : Term → List Term
  | .cons head tail => (if pick head then [head] else []) ++ project pick tail
  | _ => []

@[simp] theorem project_nil (pick : Term → Bool) : project pick .nil = [] := rfl

def keyTransitive (r : Relation) : Prop := ∀ ⦃a b c⦄, r a b → r b c → r a c

theorem keyTransitive_flip {r : Relation} (trans : keyTransitive r) : keyTransitive (Flip r) := by
  intro _ _ _ first second
  exact trans second first

def sameClass (pick : Term → Bool) (r : Relation) : Prop :=
  ∀ a b, pick a = true → pick b = true → r a b

def stableComparator (d : Dispatcher) (cmp : Term) (valid : Term → Prop) (r : Relation) : Prop :=
  respects d cmp valid r ∧
    ∀ a b, valid a → valid b → d.pure cmp #[a, b] = .ok Term.false → ¬ r a b

def picked (pick : Term → Bool) (value : Term) : List Term :=
  if pick value then [value] else []

theorem project_cons (pick : Term → Bool) (head tail : Term) :
    project pick (.cons head tail) = picked pick head ++ project pick tail := rfl

@[simp] theorem reverse_picked (pick : Term → Bool) (value : Term) :
    (picked pick value).reverse = picked pick value := by
  simp [picked]; split <;> rfl

theorem reverse_projection (pick : Term → Bool) (input acc out : Term)
    (evaluated : «reverse/2» input acc = .ok out) :
    project pick out = (project pick input).reverse ++ project pick acc := by
  cases input <;> simp [«reverse/2»] at evaluated
  · subst out
    rfl
  · have projected := reverse_projection pick _ _ _ evaluated
    simpa [project_cons, List.reverse_append, List.append_assoc] using projected

theorem commute_distinct (pick : Term → Bool) (r : Relation) (tied : sameClass pick r)
    {a b : Term} (different : ¬ r a b) :
    picked pick a ++ picked pick b = picked pick b ++ picked pick a := by
  cases ha : pick a <;> cases hb : pick b <;> simp [picked, ha, hb]
  exact (different (tied _ _ ha hb)).elim

theorem class_absent (pick : Term → Bool) (r : Relation) (valid : Term → Prop)
    (tied : sameClass pick r) (trans : keyTransitive r) {smaller head tail : Term}
    (strict : ¬ r head smaller) (chosen : pick smaller = true)
    (ordered : Run valid r (.cons head tail)) : project pick (.cons head tail) = [] := by
  have excluded : pick head = false := by
    cases check : pick head
    · rfl
    · exact (strict (tied _ _ check chosen)).elim
  rw [project_cons]
  simp only [picked, excluded, Bool.false_eq_true, ite_false, List.nil_append]
  cases tail
  case cons next rest =>
    exact class_absent pick r valid tied trans (fun later => strict (trans ordered.2.2 later)) chosen ordered.2.1
  all_goals rfl

theorem project_move_other (pick : Term → Bool) (r : Relation) (valid : Term → Prop)
    (tied : sameClass pick r) (trans : keyTransitive r) {head tail other : Term}
    (strict : ¬ r head other) (ordered : Run valid r (.cons head tail)) :
    project pick (.cons head tail) ++ picked pick other =
      picked pick other ++ project pick (.cons head tail) := by
  cases chosen : pick other
  · simp [picked, chosen]
  · rw [class_absent pick r valid tied trans strict chosen ordered]
    simp

def MergeProjection (pick : Term → Bool) (valid : Term → Prop) (r : Relation)
    (first second acc out : Term) : Prop :=
  Run valid r first → Run valid r second →
    project pick out = (project pick second).reverse ++ (project pick first).reverse ++ project pick acc

private theorem projection_take_first (pick : Term → Bool) (valid : Term → Prop) (r : Relation)
    {head tail other acc out : Term}
    (next : MergeProjection pick valid r tail other (.cons head acc) out) :
    MergeProjection pick valid r (.cons head tail) other acc out := by
  intro first second
  simpa [project_cons, List.reverse_append, List.append_assoc] using next first.2.1 second

private theorem projection_take_second (pick : Term → Bool) (valid : Term → Prop) (r : Relation)
    (tied : sameClass pick r) (trans : keyTransitive r) {head tail other rest acc out : Term}
    (strict : valid head → valid other → ¬ r head other)
    (next : MergeProjection pick valid r (.cons head tail) rest (.cons other acc) out) :
    MergeProjection pick valid r (.cons head tail) (.cons other rest) acc out := by
  intro first second
  have commute := congrArg List.reverse (project_move_other pick r valid tied trans (strict first.1 second.1) first)
  simp only [List.reverse_append, reverse_picked] at commute
  rw [next first second.2.1]
  simpa only [project_cons, List.reverse_append, reverse_picked, List.append_assoc] using
    congrArg (fun items => (project pick rest).reverse ++ items ++ project pick acc) commute.symm

def MergeStart (d : Dispatcher) (pick : Term → Bool) (valid : Term → Prop) (r : Relation)
    (keepLeft : Bool) (left rightHead cmp rightTail acc out : Term) : Prop :=
  stableComparator d cmp valid r →
    if keepLeft then MergeProjection pick valid r left (.cons rightHead rightTail) acc out
    else MergeProjection pick valid (Flip r) (.cons rightHead rightTail) left acc out

def MergeContinue (d : Dispatcher) (pick : Term → Bool) (valid : Term → Prop) (r : Relation)
    (keepLeft : Bool) (leftHead leftTail cmp right acc out : Term) : Prop :=
  stableComparator d cmp valid r →
    if keepLeft then MergeProjection pick valid r (.cons leftHead leftTail) right acc out
    else MergeProjection pick valid (Flip r) right (.cons leftHead leftTail) acc out

-- The forward merge prefers the earlier run, and the reverse merge prefers
-- the later run. An unpreferred head can pass only strictly different keys.
local macro "project_merge" pick:ident tied:ident trans:ident : tactic =>
  `(tactic| (
    intro mergeLeft mergeRight leftIH rightIH a b cmp c acc out computed obeys
    dsimp only at computed
    simp only [MergeStart, MergeContinue, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false] at leftIH rightIH ⊢
    split at computed
    all_goals try contradiction
    all_goals first
      | intro _ _
        have projected := reverse_projection $pick _ _ _ computed
        simp only [project_cons, List.reverse_append, reverse_picked, List.append_assoc] at projected ⊢
        simpa only [project, List.nil_append, List.append_nil, List.reverse_nil] using projected
      | skip
    all_goals
      obtain ⟨decided, compared, next⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp computed
      split at next
      all_goals try contradiction
      all_goals try subst decided
    all_goals first
      | exact projection_take_first _ _ _ (leftIH _ _ _ _ _ _ next obeys)
      | exact projection_take_first _ _ _ (rightIH _ _ _ _ _ _ next obeys)
      | exact projection_take_second _ _ _ $tied $trans
          (fun hv ov => obeys.2 _ _ hv ov compared) (rightIH _ _ _ _ _ _ next obeys)
      | exact projection_take_second _ _ _ (fun x y hx hy => $tied y x hy hx)
          (keyTransitive_flip $trans)
          (fun hv ov => obeys.2 _ _ ov hv compared) (leftIH _ _ _ _ _ _ next obeys)))

theorem forward_merge_stable (d : Dispatcher) (pick : Term → Bool) (valid : Term → Prop) (r : Relation)
    (tied : sameClass pick r) (trans : keyTransitive r) :
    (∀ a b cmp c acc out, «fmerge2_1/5» d a b cmp c acc = .ok out →
      MergeStart d pick valid r true a b cmp c acc out) ∧
    (∀ a b cmp c acc out, «fmerge2_2/5» d a b cmp c acc = .ok out →
      MergeContinue d pick valid r true a b cmp c acc out) := by
  apply «fmerge2_1/5».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ a b cmp c acc out, f a b cmp c acc = .ok out →
      MergeStart d pick valid r true a b cmp c acc out)
    (motive_2 := fun f => ∀ a b cmp c acc out, f a b cmp c acc = .ok out →
      MergeContinue d pick valid r true a b cmp c acc out)
  · exact Lynx.Except.admissible_returns5 (MergeStart d pick valid r true)
  · exact Lynx.Except.admissible_returns5 (MergeContinue d pick valid r true)
  · project_merge pick tied trans
  · project_merge pick tied trans

theorem reverse_merge_stable (d : Dispatcher) (pick : Term → Bool) (valid : Term → Prop) (r : Relation)
    (tied : sameClass pick r) (trans : keyTransitive r) :
    (∀ a b cmp c acc out, «rfmerge2_1/5» d a b cmp c acc = .ok out →
      MergeStart d pick valid r false a b cmp c acc out) ∧
    (∀ a b cmp c acc out, «rfmerge2_2/5» d a b cmp c acc = .ok out →
      MergeContinue d pick valid r false a b cmp c acc out) := by
  apply «rfmerge2_1/5».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ a b cmp c acc out, f a b cmp c acc = .ok out →
      MergeStart d pick valid r false a b cmp c acc out)
    (motive_2 := fun f => ∀ a b cmp c acc out, f a b cmp c acc = .ok out →
      MergeContinue d pick valid r false a b cmp c acc out)
  · exact Lynx.Except.admissible_returns5 (MergeStart d pick valid r false)
  · exact Lynx.Except.admissible_returns5 (MergeContinue d pick valid r false)
  · project_merge pick tied trans
  · project_merge pick tied trans

end Elixir.BeamJQ.IEEEPathOrderLawsTest.Fallback
