module

public import Recursive

@[expose] public section

namespace Elixir.BeamJQ.ContainmentLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Containment
open Elixir.BeamJQ.StringContainmentLawsTest (bytesTerm)

variable {family : Family}

def depthMessage : Term := bytesTerm "Containment check too deep".toUTF8.data.toList
def depthError : Term :=
  .map [(.atom "__struct__", .atom "Elixir.BeamJQ.RuntimeError"), (.atom "__exception__", Term.true),
    (.atom "exit_status", .atom "nil"), (.atom "message", depthMessage),
    (.atom "payload", .tuple #[.atom "value", depthMessage])]

def result : Outcome → Term
  | none => .tuple #[.atom "error", depthError]
  | some b => .tuple #[.atom "ok", answer (some b)]

theorem check_nodes (fuel : Nat) (enough : 10000 < fuel) (a b : Node)
    (same : a.kind = b.kind) (va : a.Valid family) (vb : b.Valid family)
    (left : ∀ x ∈ a.children, Supported family x) (right : ∀ y ∈ b.children, Supported family y) :
    «check/2» (dispatch fuel) a.encode b.encode =
      .ok (result (compareNode (matchesAt 10000) a b)) := by
  have rule := recursive_callback (family := family) 10000 1 fuel rfl enough
  have computed := node_step (depth := 0) rule a b same va vb left right
  unfold «check/2»
  rw [kind_of_node, Lynx.Except.ok_bind, kind_of_node, Lynx.Except.ok_bind, kind_test,
    ite_eq_left same, Lynx.Except.ok_bind]
  change («contains/4» (dispatch fuel) a.kind.encode a.encode b.encode (.integer (↑(0 : Nat))) >>= _) = _
  rw [computed, Lynx.Except.ok_bind]
  cases compareNode (matchesAt 10000) a b with
  | none => rfl
  | some b => cases b <;> rfl

theorem contains (fuel : Nat) (enough : 10000 < fuel) (x y : Term)
    (left : Supported family x) (right : Supported family y) (same : (readNode x).kind = (readNode y).kind) :
    «check/2» (dispatch fuel) x y = .ok (result (matchesAt 10001 x y)) := by
  obtain ⟨a, va, xs⟩ := left
  obtain ⟨b, vb, ys⟩ := right
  rw [read_encode a va, read_encode b vb] at same
  rw [show 10001 = (10000 : Nat) + 1 from rfl, matchesAt, not_missing, read_encode a va, read_encode b vb]
  exact check_nodes fuel enough a b same va vb xs ys

end Elixir.BeamJQ.ContainmentLawsTest
