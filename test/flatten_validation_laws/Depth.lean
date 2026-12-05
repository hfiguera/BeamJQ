module

public import Elixir.BeamJQ.Verification.C09LawsTest
public import Elixir.BeamJQ.Evaluator.Core
public import Elixir.BeamJQ.Flatten

@[expose] public section

namespace Elixir.BeamJQ.Verification.C09LawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core Elixir.BeamJQ.Flatten Erlang.erlang

def flattenDepthBranch : Term → Term
  | .atom "lt" => .tuple #[.atom "error", .bitstring "flatten depth must not be negative".toUTF8 0
      (Term.Bitstring.valid_aligned _)]
  | _ => .atom "run"

private theorem flatten_depth_branch_accepts_other_orders (order : Term)
    (other : order ≠ .atom "lt") : flattenDepthBranch order = .atom "run" := by
  unfold flattenDepthBranch
  split
  · exact (other rfl).elim
  · rfl

theorem flatten_depth_action_uses_classified_order (depth order : Term)
    (classified : «depth_order/1» depth = .ok order) :
    «flatten_depth_action/1» depth = .ok (flattenDepthBranch order) := by
  unfold «flatten_depth_action/1»
  rw [classified, Lynx.Except.ok_bind]
  split
  · rfl
  · rename_i _ other
    rw [flatten_depth_branch_accepts_other_orders order other]
    rfl

theorem flatten_selects_its_branch_from_depth_order_law (depth : Term)
    (required : «flatten_selects_its_branch_from_depth_order:requires/1» depth = .ok Term.true) :
    «flatten_selects_its_branch_from_depth_order:ensures/1» depth = .ok Term.true := by
  cases classified : «depth_order/1» depth with
  | error reason =>
    simp [«flatten_selects_its_branch_from_depth_order:requires/1», classified] at required
  | ok order =>
    unfold «flatten_selects_its_branch_from_depth_order:ensures/1»
    rw [flatten_depth_action_uses_classified_order depth order classified, Lynx.Except.ok_bind,
      classified, Lynx.Except.ok_bind]
    split
    · rw [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
      exact «=:=/2_self» _
    · rename_i _ other
      rw [flatten_depth_branch_accepts_other_orders order other, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
      exact «=:=/2_self» _

end Elixir.BeamJQ.Verification.C09LawsTest
