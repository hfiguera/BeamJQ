module

public import MergeSteps

@[expose] public section

namespace Elixir.BeamJQ.ObjectTransformLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Operators
open Erlang.erlang

private theorem scalar (x : Term) (h : view x = none) : «is_map/1» x = .ok Term.false := by
  cases x <;> try rfl
  simp only [view] at h; split at h <;> contradiction

private theorem is_object (o : Obj) : «is_map/1» o.encode = .ok Term.true := by
  obtain ⟨_, _ | _⟩ := o <;> rfl

private theorem descend (fuel depth : Nat) (l r : Obj) :
    «merge_member/3» (dispatch fuel) l.encode r.encode (.integer depth) =
      «merge_objects/3» (dispatch fuel) l.encode r.encode (.integer depth) := by
  obtain ⟨_, _ | _⟩ := l <;> obtain ⟨_, _ | _⟩ := r <;> rfl

private theorem member_objects (n : Nat) (l r : Obj) (vl : l.valid) (vr : r.valid) :
    member n l.encode r.encode = match n with
      | 0 => none
      | i+1 => merge (member i) l r := by
  cases n <;> rw [member, view_object _ vl, view_object _ vr]

-- The extra dispatcher call is consumed only on the recursive edge.
-- Sibling count never reduces the available depth.
theorem merge_rule (n depth fuel : Nat) (budget : depth + n = 10001) (enough : n ≤ fuel) :
    Rule fuel depth (member n) := by
  induction n using Nat.strongRecOn generalizing depth fuel with
  | ind n ih =>
    intro x y left right
    cases left with
    | leaf x h =>
      have same : member n x y = some y := by cases n <;> simp [member, h]
      simp [same, «merge_member/3», scalar x h, Term.false, returned, right]
    | obj l vl cl =>
      cases right with
      | leaf y h =>
        have same : member n l.encode y = some y := by
          cases n <;> simp [member, h, view_object _ vl]
        have safe := Safe.leaf y h
        simp [same, «merge_member/3», is_object, scalar y h, Term.true, Term.false, returned, safe]
      | obj r vr cr =>
        rw [descend, member_objects _ l r vl vr]
        cases n with
        | zero =>
          have beyond : (depth : Int) > 10000 := by omega
          simp [«merge_objects/3», «>/2_integers», beyond, Term.true, returned]
        | succ i =>
          cases fuel with
          | zero => omega
          | succ j =>
            exact merge_level (by omega) (ih i (by omega) (depth+1) j (by omega) (by omega)) l r vl vr cl cr

def message := bytes "Object merge too deep"

def outcome : Option Term → Term
  | some v => ok v
  | none =>
    .tuple #[.atom "error", .map [(.atom "__struct__", .atom "Elixir.BeamJQ.RuntimeError"),
      (.atom "__exception__", Term.true), (.atom "exit_status", .atom "nil"),
      (.atom "message", message), (.atom "payload", .tuple #[.atom "value", message])]]

private theorem catch_merge (fuel : Nat) (a b : Fields) (result : Option Term)
    (compared : «merge_objects/3» (dispatch fuel) (.map a) (.map b) (.integer 0) = returned result) :
    «binary/3» (dispatch fuel) (.atom "multiply") (.map a) (.map b) = .ok (outcome result) := by
  unfold «binary/3»
  change Lynx.Except.tryWith («merge_objects/3» (dispatch fuel) (.map a) (.map b) (.integer 0) >>= _) _ _ = _
  rw [compared]
  cases result <;> rfl

theorem multiply (fuel : Nat) (enough : 10001 ≤ fuel) (l r : Obj)
    (vl : l.valid) (vr : r.valid) (cl : Children l.fields) (cr : Children r.fields) :
    «binary/3» (dispatch fuel) (.atom "multiply") l.encode r.encode =
      .ok (outcome (merge (member 10000) l r)) := by
  have h := (merge_rule 10001 0 fuel rfl enough _ _ (.obj l vl cl) (.obj r vr cr)).1
  rw [descend, member_objects _ l r vl vr] at h
  obtain ⟨_, _ | _⟩ := l <;> obtain ⟨_, _ | _⟩ := r <;>
    exact catch_merge fuel _ _ _ h

end Elixir.BeamJQ.ObjectTransformLawsTest
