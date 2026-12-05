module

public import TraceVisit

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core
open Erlang.erlang

theorem operand_frames_law (operator left right original pipeline : Term) :
    «binary_left_uses_original_input:ensures/5» operator left right original pipeline =
      .ok Term.true := by
  simp [«binary_left_uses_original_input:ensures/5», «binary_right_frame/3», «binary_left_step/5», «=:=/2»]

def operandPair (left right : Term) : Term := .tuple #[left, right]

def operandTrace (left right : Term → Trace) (original : Term) : Trace :=
  (right original).bind fun rhs =>
    (left original).bind fun lhs => .yield (operandPair lhs rhs) .done

def operandResults (left right : Term → Trace) (original : Term) (source : List Term) :
    List Term × List Term :=
  visitTrace (fun rhs =>
    visitTrace (fun lhs unread => ([operandPair lhs rhs], unread)) (left original))
    (right original) source

theorem binary_threads_source (left right : Term → Trace) (original : Term) (source : List Term) :
    (operandTrace left right original).consume source = operandResults left right original source := by
  simp only [operandTrace, operandResults, bind_threads_source, Trace.consume]

theorem binary_pairs_right_first (left right : List Term) (original : Term) (source : List Term) :
    (operandTrace (fun _ => elementTrace left) (fun _ => elementTrace right) original).consume source =
      (right.flatMap (fun rhs => left.map (fun lhs => operandPair lhs rhs)), source) := by
  rw [binary_threads_source]
  have leftPairs : (fun rhs =>
      visitTrace (fun lhs unread => ([operandPair lhs rhs], unread)) (elementTrace left)) =
        (fun rhs unread => (left.map (fun lhs => operandPair lhs rhs), unread)) := by
    funext rhs unread
    rw [visit_results, ← List.map_eq_flatMap]
  simp only [operandResults, leftPairs, visit_results]

end Elixir.BeamJQ.CoreEvaluatorLawsTest
