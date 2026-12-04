module

public import Elixir.BeamJQ.CoreEvaluatorLawsTest
public import Elixir.BeamJQ.Evaluator.Core

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core

def recurseFrame (step value pipeline context : Term) : Term :=
  .tuple #[step, value, .cons (.tuple #[.atom "recurse", step]) pipeline, context]

theorem schedules_recursion (step value pipeline pending context : Term) :
    «schedule_recursion/5» step value pipeline pending context =
      .ok (.tuple #[value, .cons (recurseFrame step value pipeline context) pending]) :=
  rfl

theorem defers_recursion_until_after_current_law (step value pipeline pending context : Term) :
    «defers_recursion_until_after_current:ensures/5» step value pipeline pending context = .ok Term.true := by
  unfold «defers_recursion_until_after_current:ensures/5»
  rw [schedules_recursion, Lynx.Except.ok_bind]
  simp [recurseFrame, Erlang.erlang.«=:=/2»]

-- The child generator can supply any finite ordered forest for a node.
inductive RecursionForest where
  | empty
  | node (value : Term) (children siblings : RecursionForest)

def RecursionForest.preorder : RecursionForest → List Term
  | .empty => []
  | .node value children siblings => value :: (children.preorder ++ siblings.preorder)

-- Replay the scheduling action, consuming its deferred frame when the
-- finite child generator starts and resuming siblings after it finishes.
def runRecursion (step pipeline context : Term) : RecursionForest → Term →
    Except Lynx.Exception (List Term × Term)
  | .empty, pending => .ok ([], pending)
  | .node value children siblings, pending => do
    let action ← «schedule_recursion/5» step value pipeline pending context
    match action with
    | .tuple ⟨[current, .cons (.tuple ⟨[next, _, _, saved]⟩) caller]⟩ => do
      let (descendants, remaining) ← runRecursion next pipeline saved children caller
      let (later, final) ← runRecursion step pipeline context siblings remaining
      pure (current :: (descendants ++ later), final)
    | unexpected => .error (.error unexpected)

theorem finite_recursion_is_preorder (forest : RecursionForest) (step pipeline pending context : Term) :
    runRecursion step pipeline context forest pending = .ok (forest.preorder, pending) := by
  induction forest generalizing pending with
  | empty => rfl
  | node value children siblings visitChildren visitSiblings =>
    unfold runRecursion
    rw [schedules_recursion, Lynx.Except.ok_bind]
    change (do
      let (descendants, remaining) ← runRecursion step pipeline context children pending
      let (later, final) ← runRecursion step pipeline context siblings remaining
      pure (value :: (descendants ++ later), final)) = _
    rw [visitChildren, Lynx.Except.ok_bind]
    change (do
      let (later, final) ← runRecursion step pipeline context siblings pending
      pure (value :: (children.preorder ++ later), final)) = _
    rw [visitSiblings]
    rfl

end Elixir.BeamJQ.CoreEvaluatorLawsTest
