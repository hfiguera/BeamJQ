module

public import Erlang.lists
public import Elixir.BeamJQ.PathOrder

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Term Dispatcher)
open Erlang.lists

-- Quantifying over weights lets us count each distinct path, including duplicates.
def weightOf (weight : Term → Nat) : Term → Nat
  | .cons head tail => weight head + weightOf weight tail
  | _ => 0

private theorem reverse_weight (weight : Term → Nat) (input tail output : Term)
    (evaluated : «reverse/2» input tail = .ok output) :
    weightOf weight output = weightOf weight input + weightOf weight tail := by
  cases input <;> simp [«reverse/2»] at evaluated
  · subst output
    simp [weightOf]
  · have preserved := reverse_weight weight _ _ _ evaluated
    simp only [weightOf] at preserved ⊢
    omega

private def mergeLeft (weight : Term → Nat)
    (left rightHead _ rightTail acc output : Term) : Prop :=
  weightOf weight output = weightOf weight left + weight rightHead +
    weightOf weight rightTail + weightOf weight acc

private def mergeRight (weight : Term → Nat)
    (leftHead leftTail _ right acc output : Term) : Prop :=
  weightOf weight output = weight leftHead + weightOf weight leftTail +
    weightOf weight right + weightOf weight acc

-- Discard failed comparisons and split on the successful comparison results.
local macro "merge_step" w:ident : tactic =>
  `(tactic| (
    intro mergeFirst mergeSecond firstIH secondIH first second comparator fourth acc output evaluated;
    dsimp only at evaluated
    repeat' (first
      | (rw [Lynx.Except.bind_eq_ok] at evaluated
         obtain ⟨comparison, _, evaluated⟩ := evaluated)
      | split at evaluated
      | contradiction)
    all_goals (first
      | have preserved := firstIH _ _ _ _ _ _ evaluated
      | have preserved := secondIH _ _ _ _ _ _ evaluated
      | have preserved := reverse_weight $w _ _ _ evaluated)
    all_goals
      simp only [mergeLeft, mergeRight, weightOf] at preserved ⊢
      omega))

private theorem forward_merge_weight (weight : Term → Nat) (d : Dispatcher) :
    (∀ a b f c acc out, «fmerge2_1/5» d a b f c acc = .ok out →
      mergeLeft weight a b f c acc out) ∧
    (∀ a b f c acc out, «fmerge2_2/5» d a b f c acc = .ok out →
      mergeRight weight a b f c acc out) := by
  apply «fmerge2_1/5».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ a b cmp c acc out, f a b cmp c acc = .ok out →
      mergeLeft weight a b cmp c acc out)
    (motive_2 := fun f => ∀ a b cmp c acc out, f a b cmp c acc = .ok out →
      mergeRight weight a b cmp c acc out)
  · exact Lynx.Except.admissible_returns5 (mergeLeft weight)
  · exact Lynx.Except.admissible_returns5 (mergeRight weight)
  · merge_step weight
  · merge_step weight

private theorem reverse_merge_weight (weight : Term → Nat) (d : Dispatcher) :
    (∀ a b f c acc out, «rfmerge2_1/5» d a b f c acc = .ok out →
      mergeLeft weight a b f c acc out) ∧
    (∀ a b f c acc out, «rfmerge2_2/5» d a b f c acc = .ok out →
      mergeRight weight a b f c acc out) := by
  apply «rfmerge2_1/5».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ a b cmp c acc out, f a b cmp c acc = .ok out →
      mergeLeft weight a b cmp c acc out)
    (motive_2 := fun f => ∀ a b cmp c acc out, f a b cmp c acc = .ok out →
      mergeRight weight a b cmp c acc out)
  · exact Lynx.Except.admissible_returns5 (mergeLeft weight)
  · exact Lynx.Except.admissible_returns5 (mergeRight weight)
  · merge_step weight
  · merge_step weight

private def mergeRuns (weight : Term → Nat) (runs acc _ _ output : Term) : Prop :=
  weightOf weight output = weightOf (weightOf weight) runs + weightOf (weightOf weight) acc

private theorem merge_runs_weight (weight : Term → Nat) (dispatch : Dispatcher) :
    (∀ runs acc cmp direction output,
      «fmergel/4» dispatch runs acc cmp direction = .ok output →
      mergeRuns weight runs acc cmp direction output) ∧
    (∀ runs acc cmp direction output,
      «rfmergel/4» dispatch runs acc cmp direction = .ok output →
      mergeRuns weight runs acc cmp direction output) := by
  apply «fmergel/4».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ runs acc cmp direction output,
      f runs acc cmp direction = .ok output → mergeRuns weight runs acc cmp direction output)
    (motive_2 := fun f => ∀ runs acc cmp direction output,
      f runs acc cmp direction = .ok output → mergeRuns weight runs acc cmp direction output)
  · exact Lynx.Except.admissible_returns4 (mergeRuns weight)
  · exact Lynx.Except.admissible_returns4 (mergeRuns weight)
  all_goals
    intro mergeForward mergeReverse forwardIH reverseIH runs acc cmp direction output evaluated
    dsimp only at evaluated
    split at evaluated
  all_goals
    first
    | (obtain ⟨merged, mergedOk, evaluated⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
       have total := by
         first
         | exact (forward_merge_weight weight dispatch).1 _ _ _ _ _ _ mergedOk
         | exact (reverse_merge_weight weight dispatch).1 _ _ _ _ _ _ mergedOk
         | exact reverse_weight weight _ _ _ mergedOk
       have preserved := by
         first
         | exact forwardIH _ _ _ _ _ evaluated
         | exact reverseIH _ _ _ _ _ evaluated
       simp only [mergeRuns, mergeLeft, weightOf] at total preserved ⊢
       omega)
    | (have preserved := forwardIH _ _ _ _ _ evaluated
       simpa [mergeRuns, weightOf] using preserved)
    | (have preserved := reverseIH _ _ _ _ _ evaluated
       simpa [mergeRuns, weightOf] using preserved)
    | (change Except.ok _ = Except.ok _ at evaluated
       cases evaluated
       simp [mergeRuns, weightOf])
    | contradiction

private def splitRun (weight : Term → Nat) (y x _ rest run runs output : Term) : Prop :=
  weightOf weight output = weight y + weight x + weightOf weight rest +
    weightOf weight run + weightOf (weightOf weight) runs

private def splitPending (weight : Term → Nat) (y x _ rest run runs pending output : Term) : Prop :=
  weightOf weight output = weight y + weight x + weightOf weight rest +
    weightOf weight run + weightOf (weightOf weight) runs + weight pending

open Erlang.erlang in
private theorem empty_run_guard (value : Term)
    (body next : Unit → Except Lynx.Exception Term) :
    Lynx.Except.guard («==/2» value .nil) body next =
      @ite _ (value = .nil) (Classical.propDecidable _) (body ()) (next ()) := by
  classical
  by_cases empty : value = .nil
  · subst value
    simp [Term.true]
  · have unequal : «==/2» value .nil = .ok Term.false := by
      simp [«==/2», Term.equal_eq_decide, empty]
    simp [unequal, Term.false, empty]

local macro "split_step" w:ident d:ident pending:ident* : tactic =>
  `(tactic| (
    intro splitFirst splitSecond firstIH secondIH y x cmp rest run runs $pending* output evaluated;
    dsimp only at evaluated
    repeat' (first
      | (rw [Lynx.Except.bind_eq_ok] at evaluated
         obtain ⟨comparison, _, evaluated⟩ := evaluated)
      | rw [empty_run_guard] at evaluated
      | split at evaluated
      | contradiction)
    all_goals (first
      | have preserved := firstIH _ _ _ _ _ _ _ evaluated
      | have preserved := secondIH _ _ _ _ _ _ _ _ evaluated
      | have preserved := (merge_runs_weight $w $d).1 _ _ _ _ _ evaluated
      | have preserved := (merge_runs_weight $w $d).2 _ _ _ _ _ evaluated)
    all_goals
      try subst_vars
      simp only [splitRun, splitPending, mergeRuns, weightOf, Term.list] at preserved ⊢
      omega))

private theorem ascending_split_weight (weight : Term → Nat) (dispatch : Dispatcher) :
    (∀ y x cmp rest run runs output, «fsplit_1/6» dispatch y x cmp rest run runs = .ok output →
      splitRun weight y x cmp rest run runs output) ∧
    (∀ y x cmp rest run runs pending output,
      «fsplit_1_1/7» dispatch y x cmp rest run runs pending = .ok output →
      splitPending weight y x cmp rest run runs pending output) := by
  apply «fsplit_1/6».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ y x cmp rest run runs output,
      f y x cmp rest run runs = .ok output → splitRun weight y x cmp rest run runs output)
    (motive_2 := fun f => ∀ y x cmp rest run runs pending output,
      f y x cmp rest run runs pending = .ok output →
        splitPending weight y x cmp rest run runs pending output)
  · exact Lynx.Except.admissible_returns6 (splitRun weight)
  · exact Lynx.Except.admissible_returns7 (splitPending weight)
  · split_step weight dispatch
  · split_step weight dispatch pending

private theorem descending_split_weight (weight : Term → Nat) (dispatch : Dispatcher) :
    (∀ y x cmp rest run runs output, «fsplit_2/6» dispatch y x cmp rest run runs = .ok output →
      splitRun weight y x cmp rest run runs output) ∧
    (∀ y x cmp rest run runs pending output,
      «fsplit_2_1/7» dispatch y x cmp rest run runs pending = .ok output →
      splitPending weight y x cmp rest run runs pending output) := by
  apply «fsplit_2/6».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ y x cmp rest run runs output,
      f y x cmp rest run runs = .ok output → splitRun weight y x cmp rest run runs output)
    (motive_2 := fun f => ∀ y x cmp rest run runs pending output,
      f y x cmp rest run runs pending = .ok output →
        splitPending weight y x cmp rest run runs pending output)
  · exact Lynx.Except.admissible_returns6 (splitRun weight)
  · exact Lynx.Except.admissible_returns7 (splitPending weight)
  · split_step weight dispatch
  · split_step weight dispatch pending

private theorem list_sort_weight (weight : Term → Nat) (dispatch : Dispatcher)
    (cmp input output : Term) (evaluated : «sort/2» dispatch cmp input = .ok output) :
    weightOf weight output = weightOf weight input := by
  cases input
  case' cons head tail => cases tail
  all_goals
    unfold «sort/2» at evaluated
    dsimp only at evaluated
    try simp only [Lynx.Except.guard_wf] at evaluated
    repeat' (first
      | (rw [Lynx.Except.bind_eq_ok] at evaluated
         obtain ⟨comparison, _, evaluated⟩ := evaluated)
      | split at evaluated
      | contradiction)
  all_goals
    first
    | (change Except.ok _ = Except.ok _ at evaluated
       cases evaluated
       rfl)
    | (first
        | have preserved := (ascending_split_weight weight dispatch).1 _ _ _ _ _ _ _ evaluated
        | have preserved := (descending_split_weight weight dispatch).1 _ _ _ _ _ _ _ evaluated
       simp only [splitRun, weightOf, Nat.add_zero] at preserved ⊢
       omega)

/-- The fallback preserves every path's multiplicity, even when comparisons
in the batch do not form a total preorder. -/
theorem fallback_preserves_paths (weight : Term → Nat) (dispatch : Dispatcher)
    (input output : Term)
    (fallback : Elixir.BeamJQ.PathOrder.«ordered_values?/1» input = .ok Term.false)
    (evaluated : Elixir.BeamJQ.PathOrder.«sort/1» dispatch input = .ok output) :
    weightOf weight output = weightOf weight input := by
  unfold Elixir.BeamJQ.PathOrder.«sort/1» at evaluated
  rw [fallback] at evaluated
  change «sort/2» dispatch
    (.function false "Elixir.BeamJQ.PathOrder" "before?" 2 #[]) input = .ok output at evaluated
  exact list_sort_weight weight dispatch _ input output evaluated

end Elixir.BeamJQ.IEEEPathOrderLawsTest
