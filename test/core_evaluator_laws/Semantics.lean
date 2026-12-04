module

public import Elixir.BeamJQ.Evaluator.Core

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core

inductive Filter where
  | identity
  | empty
  | literal (value : Term)
  | comma (filters : List Filter)
  | pipe (left right : Filter)

mutual
  def Filter.encode : Filter → Term
    | .identity => .atom "identity"
    | .empty => .atom "empty"
    | .literal value => .tuple #[.atom "literal", value]
    | .comma filters => .tuple #[.atom "comma", encodeFilters filters]
    | .pipe left right => .tuple #[.atom "pipe", left.encode, right.encode]

  def encodeFilters : List Filter → Term
    | [] => .nil
    | first :: rest => .cons first.encode (encodeFilters rest)
end

-- Each filter denotes an ordered sequence for a single current value.
-- Comma evaluates every branch on that value, while a pipe applies its
-- right operand to each output of the left operand in order.
mutual
  def outputs : Filter → Term → List Term
    | .identity, value => [value]
    | .empty, _ => []
    | .literal value, _ => [value]
    | .comma filters, value => outputsMany filters value
    | .pipe left right, value => (outputs left value).flatMap (outputs right)

  def outputsMany : List Filter → Term → List Term
    | [], _ => []
    | first :: rest, value => outputs first value ++ outputsMany rest value
end

def through : List Filter → Term → List Term
  | [], value => [value]
  | first :: rest, value => (outputs first value).flatMap (through rest)

structure Job where
  filter : Filter
  input : Term
  pipeline : List Filter
  context : Term

def Job.encode (job : Job) : Term :=
  .tuple #[job.filter.encode, job.input, encodeFilters job.pipeline, job.context]

def Job.results (job : Job) : List Term :=
  (outputs job.filter job.input).flatMap (through job.pipeline)

def queueResults (jobs : List Job) : List Term := jobs.flatMap Job.results

inductive Operation where
  | advance
  | emit (value : Term)
  | emitChanged (value : Term)
  | evaluate (job : Job) (pending : List Job)

def Operation.encode : Operation → Term
  | .advance => .atom "advance"
  | .emit value => .tuple #[.atom "emit", value]
  | .emitChanged value => .tuple #[.atom "emit_changed", value]
  | .evaluate job pending =>
    .tuple #[.atom "evaluate", job.filter.encode, job.input, encodeFilters job.pipeline,
      Term.list (pending.map Job.encode)]

def Operation.results (original : Job) (pending : List Job) : Operation → List Term
  | .advance => queueResults pending
  | .emit value | .emitChanged value => through original.pipeline value ++ queueResults pending
  | .evaluate job following => job.results ++ queueResults following

def Job.operation (job : Job) (pending : List Job) : Operation :=
  match job.filter with
  | .identity => .emit job.input
  | .empty => .advance
  | .literal value => .emitChanged value
  | .pipe left right => .evaluate {job with filter := left, pipeline := right :: job.pipeline} pending
  | .comma [] => .advance
  | .comma [last] => .evaluate {job with filter := last} pending
  | .comma (first :: second :: rest) =>
    .evaluate {job with filter := first} ({job with filter := .comma (second :: rest)} :: pending)

theorem core_step_evaluates (job : Job) (pending : List Job) :
    «step/5» job.filter.encode job.input (encodeFilters job.pipeline)
      (Term.list (pending.map Job.encode)) job.context = .ok (job.operation pending).encode := by
  rcases job with ⟨filter, input, pipeline, context⟩
  cases filter with
  | comma children =>
    cases children with
    | nil => rfl
    | cons first rest => cases rest <;> rfl
  | _ => rfl

theorem core_step_preserves_outputs (job : Job) (pending : List Job) :
    (job.operation pending).results job pending = job.results ++ queueResults pending := by
  rcases job with ⟨filter, input, pipeline, context⟩
  cases filter with
  | identity | empty | literal =>
    simp [Job.operation, Operation.results, Job.results, outputs]
  | pipe left right =>
    simp [Job.operation, Operation.results, Job.results, outputs, through, List.flatMap_assoc]
  | comma children =>
    cases children with
    | nil => simp [Job.operation, Operation.results, Job.results, outputs, outputsMany]
    | cons first rest =>
      cases rest <;>
        simp [Job.operation, Operation.results, Job.results, queueResults, outputs, outputsMany,
          List.flatMap_append, List.append_assoc]

end Elixir.BeamJQ.CoreEvaluatorLawsTest
