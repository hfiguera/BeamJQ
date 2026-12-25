module

public import Leaves

@[expose] public section

namespace Elixir.BeamJQ.ContainmentLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Containment Erlang.erlang

variable {family : Family}

theorem not_missing (a : Node) : absent a.encode = false := by
  cases a with
  | computed d => cases d <;> rfl
  | decimal _ _ neg _ => cases neg <;> rfl
  | array tag items => cases tag <;> cases items <;> rfl
  | object fields order => cases order <;> rfl
  | _ => rfl

private theorem mismatch (a b : Node) (child : Term → Term → Outcome) (diff : a.kind ≠ b.kind) :
    compareNode child a b = some false := by
  cases a <;> cases b <;> first | rfl | exact (diff rfl).elim

private theorem below_limit (fuel depth : Nat) (within : depth ≤ 10000) (a : Node) (y : Term) :
    «nested_contains/3» (dispatch fuel) a.encode y (.integer depth) =
      (do
        let k ← «kind/1» a.encode
        let p ← «kind/1» y
        Lynx.Except.andAlso («==/2» k p) («contains/4» (dispatch fuel) k a.encode y (.integer depth))) := by
  have bound : ¬ (depth : Int) > 10000 := by omega
  unfold «nested_contains/3»
  simp only [«>/2_integers», bound, ↓reduceIte]
  cases a with
  | computed d => cases d <;> rfl
  | decimal _ _ neg _ => cases neg <;> rfl
  | array tag items => cases tag <;> cases items <;> rfl
  | object fields order => cases order <;> rfl
  | _ => rfl

theorem recursive_step {fuel depth remaining : Nat}
    (within : depth ≤ 10000) (rule : ChildRule family fuel (depth+1) (matchesAt remaining))
    (x y : Term) (left : x = missing ∨ Supported family x) (right : Supported family y) :
    «nested_contains/3» (dispatch fuel) x y (.integer depth) = .ok (answer (matchesAt (remaining+1) x y)) := by
  rcases left with rfl | ⟨a, va, xs⟩
  · have bound : ¬ (depth : Int) > 10000 := by omega
    simp [«nested_contains/3», «>/2_integers», bound, matchesAt, missing, absent, answer, Term.false]
  obtain ⟨b, vb, ys⟩ := right
  rw [below_limit fuel depth within, kind_of_node, Lynx.Except.ok_bind, kind_of_node,
    Lynx.Except.ok_bind, kind_test, matchesAt, not_missing, read_encode a va, read_encode b vb]
  by_cases same : a.kind = b.kind
  · rw [ite_eq_left same, node_step rule a b same va vb xs ys]
    rfl
  · rw [ite_eq_right same, mismatch a b _ same]
    rfl

-- The dispatcher consumes one call per nesting level, never one per sibling.
-- A child at depth 10001 reports the error even for an absent object key.
theorem recursive_callback (remaining depth fuel : Nat) (budget : depth + remaining = 10001)
    (enough : remaining < fuel) : ChildRule family fuel depth (matchesAt remaining) := by
  induction remaining generalizing depth fuel with
  | zero =>
    intro x y _ _
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [dispatch, nested, Erlang.program.«Elixir.BeamJQ.Containment:nested_contains/3».pure]
      have beyond : (depth : Int) > 10000 := by omega
      simp [«nested_contains/3», «>/2_integers», beyond, matchesAt, answer, Term.true]
  | succ n ih =>
    intro x y left right
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [dispatch, nested, Erlang.program.«Elixir.BeamJQ.Containment:nested_contains/3».pure]
      exact recursive_step (by omega) (ih (depth+1) fuel (by omega) (by omega)) x y left right

end Elixir.BeamJQ.ContainmentLawsTest
