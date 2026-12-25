module

public import Numeric
import all Lynx.Modules.Erlang.binary

@[expose] public section

namespace Elixir.BeamJQ.ContainmentLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Containment Elixir.BeamJQ.Comparison
open Elixir.BeamJQ.StringContainmentLawsTest
open Elixir.BeamJQ.IntegerComparison
open Erlang.erlang

variable {family : Family}

theorem string_step (fuel depth : Nat) (s p : List UInt8) :
    «contains/4» (dispatch fuel) Kind.string.encode (bytesTerm s) (bytesTerm p) (.integer depth) =
      .ok (answer (some (decide (p <:+: s)))) := by
  cases p with
  | nil =>
    have empty : [] <:+: s := by simp
    rw [decide_eq_true empty]
    rfl
  | cons first rest =>
    have nonempty : first :: rest ≠ [] := by simp
    unfold «contains/4»
    change (Erlang.binary.«match/2» (bytesTerm s) (bytesTerm (first :: rest)) >>= _) = _
    rw [binary_match_result _ _ nonempty, Lynx.Except.ok_bind]
    have present := find_detects_infix (first :: rest) s nonempty 0
    simp only [Nat.zero_add] at present
    rw [← present]
    cases Lynx.Binary.find [first :: rest] 0 s.length s 0 with
    | none => rfl
    | some hit => cases hit; rfl

theorem integer_step (fuel depth : Nat) (a b : Int) :
    «contains/4» (dispatch fuel) Kind.number.encode (.integer a) (.integer b) (.integer depth) =
      .ok (answer (some (decide (a = b)))) := by
  change «equal_bounded/2» _ _ = _
  unfold «equal_bounded/2»
  rw [«compare/4».eq_def]
  change («same_type/5» (.integer 3) (.integer a) (.integer b) (.integer 0) (.atom "equality") >>= _) = _
  simp only [«same_type/5».eq_def, compare_integers, Lynx.Except.ok_bind]
  by_cases lt : a < b
  · rw [integerOrder, ite_eq_left lt, decide_eq_false (by omega : a ≠ b)]; rfl
  by_cases gt : a > b
  · rw [integerOrder, ite_eq_right lt, ite_eq_left gt, decide_eq_false (by omega : a ≠ b)]; rfl
  rw [integerOrder, ite_eq_right lt, ite_eq_right gt, decide_eq_true (by omega : a = b)]
  rfl

theorem node_step {fuel depth : Nat} {child : Term → Term → Outcome}
    (rule : ChildRule family fuel (depth+1) child) (a b : Node) (same : a.kind = b.kind)
    (va : a.Valid family) (vb : b.Valid family)
    (left : ∀ x ∈ a.children, Supported family x) (right : ∀ y ∈ b.children, Supported family y) :
    «contains/4» (dispatch fuel) a.kind.encode a.encode b.encode (.integer depth) =
      .ok (answer (compareNode child a b)) := by
  cases a <;> cases b <;> simp only [Node.kind] at same <;> try contradiction
  case integer.integer => exact integer_step _ _ _ _
  case integer.computed n d =>
    have ok : (roundedInteger n).isSome := by simp only [Node.Valid] at va vb; grind
    exact (mixed_steps fuel depth n d ok).1
  case computed.integer d n =>
    have ok : (roundedInteger n).isSome := by simp only [Node.Valid] at va vb; grind
    exact (mixed_steps fuel depth n d ok).2
  case computed.computed => exact computed_step _ _ _ _
  case decimal.decimal => exact decimal_step _ _ _ _ _ _ _ _ _ _
  case string.string => exact string_step _ _ _ _
  case array.array => exact array_step rule _ _ _ _ left right
  case object.object => exact object_step rule _ _ _ _ va vb left right
  all_goals try (simp only [Node.Valid] at va vb; grind)
  all_goals
    change «equal_bounded/2» _ _ = _
    unfold «equal_bounded/2»
    rw [«compare/4».eq_def]
  case null.null =>
    change («same_type/5» (.integer 0) (.atom "nil") (.atom "nil") (.integer 0) (.atom "equality") >>= _) = _
    rw [«same_type/5».eq_def]; rfl
  case no.no =>
    change («same_type/5» (.integer 1) Term.false Term.false (.integer 0) (.atom "equality") >>= _) = _
    rw [«same_type/5».eq_def]; rfl
  case yes.yes =>
    change («same_type/5» (.integer 2) Term.true Term.true (.integer 0) (.atom "equality") >>= _) = _
    rw [«same_type/5».eq_def]; rfl

end Elixir.BeamJQ.ContainmentLawsTest
