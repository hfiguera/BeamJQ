module

public import Containers

@[expose] public section

namespace Elixir.BeamJQ.ContainmentLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Containment Elixir.BeamJQ.Comparison
open Elixir.BeamJQ.DecimalComparisonLawsTest
open Erlang.erlang

private theorem numeric_step (fuel depth : Nat) (x y : Term) (o : Ordering)
    (left : «rank/1» x = .ok (.integer 3)) (right : «rank/1» y = .ok (.integer 3))
    (ordered : Elixir.BeamJQ.Number.«compare/2» x y = .ok (orderAtom o)) :
    «contains/4» (dispatch fuel) Kind.number.encode x y (.integer depth) =
      .ok (answer (some (decide (o = .eq)))) := by
  change «equal_bounded/2» _ _ = _
  unfold «equal_bounded/2»
  rw [«compare/4».eq_def]
  simp only [left, right, Lynx.Except.ok_bind]
  change («same_type/5» (.integer 3) x y (.integer 0) (.atom "equality") >>= _) = _
  simp only [«same_type/5».eq_def, ordered, Lynx.Except.ok_bind]
  cases o <;> rfl

theorem decimal_step (fuel depth : Nat) (a b : List UInt8) (i j : Int) (sa sb : Bool) (x y : Term) :
    «contains/4» (dispatch fuel) Kind.number.encode (Node.decimal a i sa x).encode
      (Node.decimal b j sb y).encode (.integer depth) =
      .ok (answer (some (decide (decimalOrder a i sa b j sb = .eq)))) := by
  apply numeric_step
  · cases sa <;> rfl
  · cases sb <;> rfl
  · unfold Elixir.BeamJQ.Number.«compare/2»
    exact compare_stored_coefficients a i sa b j sb x y

def doubleOrder : Double → Double → Ordering
  | .nan, _ => .lt
  | _, .nan => .gt
  | .neg, .neg | .pos, .pos => .eq
  | .neg, _ | _, .pos => .lt
  | .pos, _ | _, .neg => .gt
  | .finite a, .finite b => compareOfLessAndEq a.toRat b.toRat

private theorem converted (d : Double) : Elixir.BeamJQ.Number.«double/1» (Node.computed d).encode =
    .ok d.value := by cases d <;> unfold Elixir.BeamJQ.Number.«double/1» <;> rfl

private theorem rounded (n : Int) (valid : (roundedInteger n).isSome) :
    ∃ d, roundedInteger n = some d ∧ Elixir.BeamJQ.Number.«double/1» (.integer n) = .ok d.value := by
  rw [integer_double]
  unfold roundedInteger at *
  split at valid <;> simp_all [Double.value]

private theorem double_order (a b : Double) :
    Elixir.BeamJQ.Number.«order/2» a.value b.value = .ok (orderAtom (doubleOrder a b)) := by
  cases a <;> cases b <;> unfold Elixir.BeamJQ.Number.«order/2»
  case finite.finite x y =>
    simp only [Double.value, doubleOrder]
    cases ordered : compareOfLessAndEq x.toRat y.toRat <;>
      simp [«==/2», «</2», Term.compare_floats, ordered, orderAtom, Term.true, Term.false]
  all_goals rfl

private theorem binary64_step (fuel depth : Nat) (x y : Term) (a b : Double)
    (left : «rank/1» x = .ok (.integer 3)) (right : «rank/1» y = .ok (.integer 3))
    (branch : Elixir.BeamJQ.Number.«compare/2» x y =
      (Elixir.BeamJQ.Number.«double/1» x >>= fun i =>
        Elixir.BeamJQ.Number.«double/1» y >>= fun j => Elixir.BeamJQ.Number.«order/2» i j))
    (first : Elixir.BeamJQ.Number.«double/1» x = .ok a.value)
    (last : Elixir.BeamJQ.Number.«double/1» y = .ok b.value) :
    «contains/4» (dispatch fuel) Kind.number.encode x y (.integer depth) =
      .ok (answer (some (a.equal b))) := by
  have same : a.equal b = decide (doubleOrder a b = .eq) := by
    cases a <;> cases b <;> try rfl
    rename_i x y
    by_cases lt : x.toRat < y.toRat
    · simp [Double.equal, doubleOrder, compareOfLessAndEq, lt, Rat.ne_of_lt lt]
    · simp [Double.equal, doubleOrder, compareOfLessAndEq, lt]
  rw [same]
  apply numeric_step _ _ _ _ _ left right
  rw [branch, first, Lynx.Except.ok_bind, last, Lynx.Except.ok_bind, double_order]

theorem computed_step (fuel depth : Nat) (a b : Double) :
    «contains/4» (dispatch fuel) Kind.number.encode (Node.computed a).encode (Node.computed b).encode
      (.integer depth) = .ok (answer (some (a.equal b))) := by
  exact binary64_step _ _ _ _ a b (by cases a <;> rfl) (by cases b <;> rfl)
    (by unfold Elixir.BeamJQ.Number.«compare/2»; rfl) (converted a) (converted b)

theorem mixed_steps (fuel depth : Nat) (n : Int) (d : Double) (valid : (roundedInteger n).isSome) :
    «contains/4» (dispatch fuel) Kind.number.encode (.integer n) (Node.computed d).encode (.integer depth) =
      .ok (answer ((roundedInteger n).map fun a => a.equal d)) ∧
    «contains/4» (dispatch fuel) Kind.number.encode (Node.computed d).encode (.integer n) (.integer depth) =
      .ok (answer ((roundedInteger n).map fun b => d.equal b)) := by
  obtain ⟨i, h, read⟩ := rounded n valid
  rw [h]
  have rank : «rank/1» (Node.computed d).encode = .ok (.integer 3) := by cases d <;> rfl
  constructor
  · exact binary64_step _ _ _ _ i d rfl rank (by unfold Elixir.BeamJQ.Number.«compare/2»; rfl)
      read (converted d)
  · exact binary64_step _ _ _ _ d i rank rfl (by unfold Elixir.BeamJQ.Number.«compare/2»; rfl)
      (converted d) read

end Elixir.BeamJQ.ContainmentLawsTest
