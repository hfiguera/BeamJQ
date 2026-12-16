module

public import Erlang.beamjq_otp_lists

@[expose] public section

namespace Elixir.BeamJQ.ObjectLawsTest

open Lynx (Term)
open Erlang.beamjq_otp_lists
open Erlang.lists («reverse/2»)

set_option maxHeartbeats 1200000

def weightOf (weight : Term → Nat) : Term → Nat
  | .cons head tail => weight head + weightOf weight tail
  | _ => 0

def runsWeight (weight : Term → Nat) : Term → Nat := weightOf (weightOf weight)

private theorem reverse_weight (weight : Term → Nat) (input tail output : Term)
    (evaluated : «reverse/2» input tail = .ok output) :
    weightOf weight output = weightOf weight input + weightOf weight tail := by
  cases input <;> simp [«reverse/2»] at evaluated
  · subst output
    simp [weightOf]
  · have preserved := reverse_weight weight _ _ _ evaluated
    simp only [weightOf] at preserved ⊢
    omega

-- The native merge stores up to three heads separately from their lists.
private def twoLists (w : Term → Nat) (a b bs acc out : Term) : Prop :=
  weightOf w out = weightOf w a + w b + weightOf w bs + weightOf w acc

private def twoHeads (w : Term → Nat) (a b bs acc x out : Term) : Prop :=
  weightOf w out = weightOf w a + w b + weightOf w bs + weightOf w acc + w x

local macro "two_way_merge" w:ident pending:ident* : tactic =>
  `(tactic| (
    intro first second firstIH secondIH a b c acc $pending* out evaluated
    dsimp only at evaluated
    simp only [Lynx.Except.guard_wf] at evaluated
    repeat' (first
      | split at evaluated
      | contradiction)
    all_goals try subst_vars
    all_goals
      first
      | have conserved := firstIH _ _ _ _ _ evaluated
      | have conserved := secondIH _ _ _ _ _ _ evaluated
      | have conserved := reverse_weight $w _ _ _ evaluated
    all_goals
      simp only [twoLists, twoHeads, weightOf] at conserved ⊢
      first | omega | grind only [Term.cons.injEq]))

private theorem merge_two_weight (w : Term → Nat) :
    (∀ a b c acc out, «merge2_1/4» a b c acc = .ok out → twoLists w a b c acc out) ∧
    (∀ a b c acc h out, «merge2_2/5» a b c acc h = .ok out → twoHeads w a b c acc h out) := by
  apply «merge2_1/4».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ a b c acc out, f a b c acc = .ok out → twoLists w a b c acc out)
    (motive_2 := fun f => ∀ a b c acc h out, f a b c acc h = .ok out → twoHeads w a b c acc h out)
  · exact Lynx.Except.admissible_returns4 (twoLists w)
  · exact Lynx.Except.admissible_returns5 (twoHeads w)
  · two_way_merge w
  · two_way_merge w pending

private theorem reverse_merge_two_weight (w : Term → Nat) :
    (∀ a b c acc out, «rmerge2_1/4» a b c acc = .ok out → twoLists w a b c acc out) ∧
    (∀ a b c acc h out, «rmerge2_2/5» a b c acc h = .ok out → twoHeads w a b c acc h out) := by
  apply «rmerge2_1/4».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ a b c acc out, f a b c acc = .ok out → twoLists w a b c acc out)
    (motive_2 := fun f => ∀ a b c acc h out, f a b c acc h = .ok out → twoHeads w a b c acc h out)
  · exact Lynx.Except.admissible_returns4 (twoLists w)
  · exact Lynx.Except.admissible_returns5 (twoHeads w)
  · two_way_merge w
  · two_way_merge w pending

private def threeWay (w : Term → Nat) (a acc b bs c cs out : Term) : Prop :=
  weightOf w out = weightOf w a + weightOf w acc + w b + weightOf w bs + w c + weightOf w cs

private def threeWayLeft (w : Term → Nat) (a h acc b c cs out : Term) : Prop :=
  weightOf w out = weightOf w a + w h + weightOf w acc + weightOf w b + w c + weightOf w cs

private def threeWayPending (w : Term → Nat) (a h b bs acc c out : Term) : Prop :=
  weightOf w out = weightOf w a + w h + w b + weightOf w bs + weightOf w acc + weightOf w c

local macro "three_way_merge" w:ident short:ident* : tactic => do
  let introSteps ← if short.isEmpty then
    `(tactic| intro f₁ f₂ f₃ f₄ ih₁ ih₂ ih₃ ih₄)
  else
    `(tactic| intro f₁ f₂ ih₁ ih₂)
  `(tactic| (
    $introSteps
    intro a b c d e f out evaluated
    dsimp only at evaluated
    simp only [Lynx.Except.guard_wf] at evaluated
    repeat' (first
      | split at evaluated
      | contradiction)
    all_goals try subst_vars
    all_goals
      first
      | have conserved := ih₁ _ _ _ _ _ _ _ evaluated
      | have conserved := ih₂ _ _ _ _ _ _ _ evaluated
      | have conserved := ih₃ _ _ _ _ _ _ _ evaluated
      | have conserved := ih₄ _ _ _ _ _ _ _ evaluated
      | have conserved := (merge_two_weight $w).1 _ _ _ _ _ evaluated
      | have conserved := (merge_two_weight $w).2 _ _ _ _ _ _ evaluated
      | have conserved := (reverse_merge_two_weight $w).1 _ _ _ _ _ evaluated
      | have conserved := (reverse_merge_two_weight $w).2 _ _ _ _ _ _ evaluated
    all_goals
      simp only [threeWay, threeWayLeft, threeWayPending, twoLists, twoHeads, weightOf] at conserved ⊢
      first | omega | grind only [Term.cons.injEq]))

private theorem merge_three_weight (w : Term → Nat) :
    (∀ a b c d e f out, «merge3_1/6» a b c d e f = .ok out → threeWay w a b c d e f out) ∧
    (∀ a b c d e f out, «merge3_21_3/6» a b c d e f = .ok out → threeWayPending w a b c d e f out) ∧
    (∀ a b c d e f out, «merge3_2/6» a b c d e f = .ok out → threeWayLeft w a b c d e f out) ∧
    (∀ a b c d e f out, «merge3_12_3/6» a b c d e f = .ok out → threeWayPending w a b c d e f out) := by
  apply «merge3_1/6».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ a b c d e g out, f a b c d e g = .ok out → threeWay w a b c d e g out)
    (motive_2 := fun f => ∀ a b c d e g out, f a b c d e g = .ok out → threeWayPending w a b c d e g out)
    (motive_3 := fun f => ∀ a b c d e g out, f a b c d e g = .ok out → threeWayLeft w a b c d e g out)
    (motive_4 := fun f => ∀ a b c d e g out, f a b c d e g = .ok out → threeWayPending w a b c d e g out)
  · exact Lynx.Except.admissible_returns6 (threeWay w)
  · exact Lynx.Except.admissible_returns6 (threeWayPending w)
  · exact Lynx.Except.admissible_returns6 (threeWayLeft w)
  · exact Lynx.Except.admissible_returns6 (threeWayPending w)
  · three_way_merge w
  · three_way_merge w short
  · three_way_merge w
  · three_way_merge w short

private theorem reverse_merge_three_weight (w : Term → Nat) :
    (∀ a b c d e f out, «rmerge3_1/6» a b c d e f = .ok out → threeWay w a b c d e f out) ∧
    (∀ a b c d e f out, «rmerge3_21_3/6» a b c d e f = .ok out → threeWayPending w a b c d e f out) ∧
    (∀ a b c d e f out, «rmerge3_2/6» a b c d e f = .ok out → threeWayLeft w a b c d e f out) ∧
    (∀ a b c d e f out, «rmerge3_12_3/6» a b c d e f = .ok out → threeWayPending w a b c d e f out) := by
  apply «rmerge3_1/6».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ a b c d e g out, f a b c d e g = .ok out → threeWay w a b c d e g out)
    (motive_2 := fun f => ∀ a b c d e g out, f a b c d e g = .ok out → threeWayPending w a b c d e g out)
    (motive_3 := fun f => ∀ a b c d e g out, f a b c d e g = .ok out → threeWayLeft w a b c d e g out)
    (motive_4 := fun f => ∀ a b c d e g out, f a b c d e g = .ok out → threeWayPending w a b c d e g out)
  · exact Lynx.Except.admissible_returns6 (threeWay w)
  · exact Lynx.Except.admissible_returns6 (threeWayPending w)
  · exact Lynx.Except.admissible_returns6 (threeWayLeft w)
  · exact Lynx.Except.admissible_returns6 (threeWayPending w)
  · three_way_merge w
  · three_way_merge w short
  · three_way_merge w
  · three_way_merge w short

private def mergePass (w : Term → Nat) (runs acc out : Term) : Prop :=
  weightOf w out = runsWeight w runs + runsWeight w acc

private theorem merge_pass_weight (w : Term → Nat) :
    (∀ runs acc out, «mergel/2» runs acc = .ok out → mergePass w runs acc out) ∧
    (∀ runs acc out, «rmergel/2» runs acc = .ok out → mergePass w runs acc out) := by
  apply «mergel/2».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ runs acc out, f runs acc = .ok out → mergePass w runs acc out)
    (motive_2 := fun f => ∀ runs acc out, f runs acc = .ok out → mergePass w runs acc out)
  · exact Lynx.Except.admissible_returns2 (mergePass w)
  · exact Lynx.Except.admissible_returns2 (mergePass w)
  all_goals
    intro mergeForward mergeReverse forwardIH reverseIH runs acc output evaluated
    dsimp only at evaluated
    split at evaluated
  all_goals
    first
    | (obtain ⟨merged, mergedOk, evaluated⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
       have total := by
         first
         | exact (merge_two_weight w).1 _ _ _ _ _ mergedOk
         | exact (reverse_merge_two_weight w).1 _ _ _ _ _ mergedOk
         | exact (merge_three_weight w).1 _ _ _ _ _ _ _ mergedOk
         | exact (reverse_merge_three_weight w).1 _ _ _ _ _ _ _ mergedOk
         | exact reverse_weight w _ _ _ mergedOk
       have preserved := by
         first
         | exact forwardIH _ _ _ evaluated
         | exact reverseIH _ _ _ evaluated
       simp only [mergePass, runsWeight, twoLists, threeWay, weightOf] at total preserved ⊢
       omega)
    | (have preserved := forwardIH _ _ _ evaluated
       simpa [mergePass, runsWeight, weightOf] using preserved)
    | (have preserved := reverseIH _ _ _ evaluated
       simpa [mergePass, runsWeight, weightOf] using preserved)
    | (change Except.ok _ = Except.ok _ at evaluated
       cases evaluated
       simp [mergePass, runsWeight, weightOf])
    | contradiction

private def splitRun (w : Term → Nat) (x y tail run runs out : Term) : Prop :=
  weightOf w out = w x + w y + weightOf w tail + weightOf w run + runsWeight w runs

private def splitPending (w : Term → Nat) (x y tail run runs pending out : Term) : Prop :=
  weightOf w out = w x + w y + weightOf w tail + weightOf w run + runsWeight w runs + w pending

local macro "split_weight" w:ident pending:ident* : tactic =>
  `(tactic| (
    intro splitFirst splitSecond firstIH secondIH x y rest run runs $pending* out evaluated
    dsimp only at evaluated
    simp only [Lynx.Except.guard_wf] at evaluated
    repeat' (first
      | split at evaluated
      | contradiction)
    all_goals try subst_vars
    all_goals
      first
      | have conserved := firstIH _ _ _ _ _ _ evaluated
      | have conserved := secondIH _ _ _ _ _ _ _ evaluated
      | have conserved := (merge_pass_weight $w).1 _ _ _ evaluated
      | have conserved := (merge_pass_weight $w).2 _ _ _ evaluated
      | (obtain ⟨reversed, reversal, merged⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
         have runWeight := reverse_weight (weightOf $w) _ _ _ reversal
         have conserved := (merge_pass_weight $w).1 _ _ _ merged
         simp only [splitRun, splitPending, mergePass, runsWeight, weightOf, Term.list] at runWeight conserved ⊢
         omega)
    all_goals
      simp only [splitRun, splitPending, mergePass, runsWeight, weightOf, Term.list] at conserved ⊢
      first | omega | grind only [Term.cons.injEq]))

private theorem split_ascending_weight (w : Term → Nat) :
    (∀ x y tail run runs out, «split_1/5» x y tail run runs = .ok out → splitRun w x y tail run runs out) ∧
    (∀ x y tail run runs h out, «split_1_1/6» x y tail run runs h = .ok out → splitPending w x y tail run runs h out) := by
  apply «split_1/5».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ x y tail run runs out, f x y tail run runs = .ok out → splitRun w x y tail run runs out)
    (motive_2 := fun f => ∀ x y tail run runs h out, f x y tail run runs h = .ok out → splitPending w x y tail run runs h out)
  · exact Lynx.Except.admissible_returns5 (splitRun w)
  · exact Lynx.Except.admissible_returns6 (splitPending w)
  · split_weight w
  · split_weight w pending

private theorem split_descending_weight (w : Term → Nat) :
    (∀ x y tail run runs out, «split_2/5» x y tail run runs = .ok out → splitRun w x y tail run runs out) ∧
    (∀ x y tail run runs h out, «split_2_1/6» x y tail run runs h = .ok out → splitPending w x y tail run runs h out) := by
  apply «split_2/5».mutual_fixpoint_induct
    (motive_1 := fun f => ∀ x y tail run runs out, f x y tail run runs = .ok out → splitRun w x y tail run runs out)
    (motive_2 := fun f => ∀ x y tail run runs h out, f x y tail run runs h = .ok out → splitPending w x y tail run runs h out)
  · exact Lynx.Except.admissible_returns5 (splitRun w)
  · exact Lynx.Except.admissible_returns6 (splitPending w)
  · split_weight w
  · split_weight w pending

private def initialRun (w : Term → Nat) (x tail run out : Term) : Prop :=
  weightOf w out = w x + weightOf w tail + weightOf w run

private theorem equal_prefix_weight (w : Term → Nat) :
    ∀ x tail run out, «sort_1/3» x tail run = .ok out → initialRun w x tail run out := by
  apply «sort_1/3».fixpoint_induct
    (motive := fun f => ∀ x tail run out, f x tail run = .ok out → initialRun w x tail run out)
  · exact Lynx.Except.admissible_returns3 (initialRun w)
  intro again ih x tail run out evaluated
  dsimp only at evaluated
  simp only [Lynx.Except.guard_wf] at evaluated
  repeat' (first
    | split at evaluated
    | contradiction)
  all_goals try subst_vars
  all_goals
    first
    | have conserved := ih _ _ _ _ evaluated
    | have conserved := (split_ascending_weight w).1 _ _ _ _ _ _ evaluated
    | have conserved := reverse_weight w _ _ _ evaluated
    | (obtain ⟨reversed, reversal, divided⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
       have runWeight := reverse_weight w _ _ _ reversal
       have conserved := (split_descending_weight w).1 _ _ _ _ _ _ divided
       simp only [initialRun, splitRun, runsWeight, weightOf] at runWeight conserved ⊢
       first | omega | grind only [Term.cons.injEq])
  all_goals
    simp only [initialRun, splitRun, runsWeight, weightOf] at conserved ⊢
    first | omega | grind only [Term.cons.injEq]

theorem native_sort_preserves_weight (w : Term → Nat) (input output : Term)
    (evaluated : «sort/1» input = .ok output) :
    weightOf w output = weightOf w input := by
  unfold «sort/1» at evaluated
  dsimp only at evaluated
  simp only [Lynx.Except.guard_wf] at evaluated
  repeat' (first
    | split at evaluated
    | contradiction)
  all_goals try subst_vars
  all_goals try
    change Except.ok _ = Except.ok _ at evaluated
    have equation := Except.ok.inj evaluated
    subst output
    simp_all only [Term.list, weightOf, Term.cons.injEq, and_true, Nat.add_zero]
  all_goals
    first
    | omega
    | grind only [Term.cons.injEq, weightOf]
    | (first
        | have conserved := equal_prefix_weight w _ _ _ _ evaluated
        | have conserved := (split_ascending_weight w).1 _ _ _ _ _ _ evaluated
        | have conserved := (split_descending_weight w).1 _ _ _ _ _ _ evaluated
       simp only [initialRun, splitRun, runsWeight, weightOf] at conserved ⊢
       first | omega | grind only [Term.cons.injEq])

private theorem weight_counts [BEq Term] (value : Term) (items : List Term) :
    weightOf (fun item => if item == value then 1 else 0) (.list items) = items.count value := by
  induction items with
  | nil => rfl
  | cons head tail ih => simp [weightOf, List.count_cons, ih, Nat.add_comm]

theorem native_sort_preserves_permutation (input output : List Term)
    (evaluated : «sort/1» (.list input) = .ok (.list output)) : output.Perm input := by
  classical
  letI : BEq Term := ⟨fun a b => decide (a = b)⟩
  letI : LawfulBEq Term := {
    eq_of_beq := of_decide_eq_true
    rfl := by intro a; exact of_decide_eq_self_eq_true a }
  apply List.perm_iff_count.mpr
  intro item
  have conserved := native_sort_preserves_weight (fun entry => if entry == item then 1 else 0) _ _ evaluated
  simpa only [weight_counts] using conserved

end Elixir.BeamJQ.ObjectLawsTest
