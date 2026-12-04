module

public import Elixir.BeamJQ.CoreEvaluatorLawsTest
public import Elixir.BeamJQ.Evaluator.Core

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core
open Erlang.erlang

def arrayResume (rest index pipeline context : Term) : Term :=
  .tuple #[.atom "array_items", .tuple #[rest, index], pipeline, context]

def arrayEmit (value pending : Term) : Term := .tuple #[.atom "emit", value, pending]

private theorem resumes_array_iteration (value next rest pipeline pending context : Term) (index : Int) :
    «array_item/5» (.cons value (.cons next rest)) (.integer index) pipeline pending context =
      .ok (arrayEmit value (.cons (arrayResume (.cons next rest) (.integer (index + 1)) pipeline context) pending)) :=
  rfl

theorem resumes_array_iteration_law (value next rest index pipeline pending context : Term)
    (required : «resumes_array_iteration:requires/7» value next rest index pipeline pending context =
      .ok Term.true) :
    «resumes_array_iteration:ensures/7» value next rest index pipeline pending context = .ok Term.true := by
  unfold «resumes_array_iteration:requires/7» at required
  cases index <;> simp [«is_integer/1», Term.true, Term.false] at required
  unfold «resumes_array_iteration:ensures/7»
  rw [resumes_array_iteration, Lynx.Except.ok_bind]
  simp [arrayEmit, arrayResume, «=:=/2»]

-- A cursor either advances with no output, yields its last item with the
-- caller's queue intact, or adds one next cursor ahead of that queue.
inductive ArrayVisits (pipeline pending context : Term) : Nat → List Term → List (Term × Nat) → Prop
  | empty {index : Nat}
      (step : «array_item/5» .nil (.integer index) pipeline pending context = .ok (.atom "advance")) :
      ArrayVisits pipeline pending context index [] []
  | last {value : Term} {index : Nat}
      (step : «array_item/5» (.cons value .nil) (.integer index) pipeline pending context =
        .ok (arrayEmit value pending)) :
      ArrayVisits pipeline pending context index [value] [(value, index)]
  | more {value next : Term} {rest : List Term} {index : Nat} {visited : List (Term × Nat)}
      (step : «array_item/5» (Term.list (value :: next :: rest)) (.integer index) pipeline pending context =
        .ok (arrayEmit value (.cons (arrayResume (Term.list (next :: rest)) (.integer (index + 1 : Nat))
          pipeline context) pending)))
      (remaining : ArrayVisits pipeline pending context (index + 1) (next :: rest) visited) :
      ArrayVisits pipeline pending context index (value :: next :: rest) ((value, index) :: visited)

theorem array_cursor_visits_in_order (values : List Term) (index : Nat) (pipeline pending context : Term) :
    ArrayVisits pipeline pending context index values (values.zipIdx index) := by
  induction values generalizing index with
  | nil => exact .empty rfl
  | cons value following ih =>
    cases following with
    | nil => exact .last rfl
    | cons next rest =>
      apply ArrayVisits.more _ (ih (index + 1))
      simpa only [Int.natCast_add, Int.natCast_one] using
        resumes_array_iteration value next (Term.list rest) pipeline pending context index

end Elixir.BeamJQ.CoreEvaluatorLawsTest
