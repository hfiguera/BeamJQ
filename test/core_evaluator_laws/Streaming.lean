module

public import InputEffects

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core

inductive StreamFilter where
  | identity
  | literal (value : Term)
  | empty
  | inputs (allowance : Nat)
  | comma (filters : List StreamFilter)
  | pipe (left right : StreamFilter)

mutual
  def StreamFilter.encode : StreamFilter → Term
    | .identity => .atom "identity"
    | .literal value => .tuple #[.atom "literal", value]
    | .empty => .atom "empty"
    | .inputs _ => .atom "inputs"
    | .comma filters => .tuple #[.atom "comma", encodeStreamFilters filters]
    | .pipe left right => .tuple #[.atom "pipe", left.encode, right.encode]

  def encodeStreamFilters : List StreamFilter → Term
    | [] => .nil
    | first :: rest => .cons first.encode (encodeStreamFilters rest)
end

mutual
  def meaning : StreamFilter → Term → Trace
    | .identity, value => .yield value .done
    | .literal value, _ => .yield value .done
    | .empty, _ => .done
    | .inputs allowance, _ => allInputs allowance
    | .comma branches, input => meaningMany branches input
    | .pipe left right, input => (meaning left input).bind (meaning right)

  def meaningMany : List StreamFilter → Term → Trace
    | [], _ => .done
    | first :: rest, input => (meaning first input).append (meaningMany rest input)
end

def pipelineTrace : List StreamFilter → Term → Trace
  | [], value => .yield value .done
  | first :: rest, value => (meaning first value).bind (pipelineTrace rest)

structure StreamJob where
  filter : StreamFilter
  input : Term
  pipeline : List StreamFilter
  context : Term

def StreamJob.encode (job : StreamJob) : Term :=
  .tuple #[job.filter.encode, job.input, encodeStreamFilters job.pipeline, job.context]

def StreamJob.trace (job : StreamJob) : Trace :=
  (meaning job.filter job.input).bind (pipelineTrace job.pipeline)

def queueTrace : List StreamJob → Trace
  | [] => .done
  | first :: rest => first.trace.append (queueTrace rest)

inductive StreamOperation where
  | advance
  | emit (value : Term)
  | emitChanged (value : Term)
  | evaluate (next : StreamJob) (pending : List StreamJob)
  | readInputs (allowance : Nat)

def StreamJob.next (job : StreamJob) (pending : List StreamJob) : StreamOperation :=
  match job.filter with
  | .identity => .emit job.input
  | .literal value => .emitChanged value
  | .empty => .advance
  | .inputs allowance => .readInputs allowance
  | .pipe left right => .evaluate {job with filter := left, pipeline := right :: job.pipeline} pending
  | .comma [] => .advance
  | .comma [last] => .evaluate {job with filter := last} pending
  | .comma (first :: second :: rest) =>
    .evaluate {job with filter := first} ({job with filter := .comma (second :: rest)} :: pending)

def StreamOperation.encode (job : StreamJob) (pending : List StreamJob) : StreamOperation → Term
  | .advance => .atom "advance"
  | .emit value => .tuple #[.atom "emit", value]
  | .emitChanged value => .tuple #[.atom "emit_changed", value]
  | .evaluate next following =>
    .tuple #[.atom "evaluate", next.filter.encode, next.input, encodeStreamFilters next.pipeline,
      Term.list (following.map StreamJob.encode)]
  | .readInputs allowance =>
    let remaining := {job with filter := .inputs (allowance - 1)}
    .tuple #[.atom "read_inputs", Term.list ((remaining :: pending).map StreamJob.encode)]

def StreamOperation.trace (job : StreamJob) (pending : List StreamJob) : StreamOperation → Trace
  | .advance => queueTrace pending
  | .emit value | .emitChanged value => (pipelineTrace job.pipeline value).append (queueTrace pending)
  | .evaluate next following => queueTrace (next :: following)
  | .readInputs 0 => .read (fun _ => queueTrace pending) (queueTrace pending)
  | .readInputs (allowance + 1) =>
    let remaining := {job with filter := .inputs allowance}
    .read (fun value => (pipelineTrace job.pipeline value).append (queueTrace (remaining :: pending)))
      (queueTrace pending)

theorem streaming_step_evaluates (job : StreamJob) (pending : List StreamJob) :
    «step/5» job.filter.encode job.input (encodeStreamFilters job.pipeline)
      (Term.list (pending.map StreamJob.encode)) job.context =
      .ok ((job.next pending).encode job pending) := by
  rcases job with ⟨filter, input, pipeline, context⟩
  cases filter with
  | comma children =>
    cases children with
    | nil => rfl
    | cons first rest => cases rest <;> rfl
  | _ => rfl

theorem streaming_step_preserves_trace (job : StreamJob) (pending : List StreamJob) :
    (job.next pending).trace job pending = queueTrace (job :: pending) := by
  rcases job with ⟨filter, input, pipeline, context⟩
  cases filter with
  | identity | literal | empty =>
    simp [StreamJob.next, StreamOperation.trace, queueTrace, StreamJob.trace, meaning,
      Trace.bind, Trace.append, trace_append_done]
  | pipe left right =>
    simp [StreamJob.next, StreamOperation.trace, queueTrace, StreamJob.trace, meaning,
      pipelineTrace, trace_bind_assoc]
  | comma children =>
    cases children with
    | nil => simp [StreamJob.next, StreamOperation.trace, queueTrace, StreamJob.trace,
        meaning, meaningMany, Trace.bind, Trace.append]
    | cons first rest =>
      cases rest <;>
        simp [StreamJob.next, StreamOperation.trace, queueTrace, StreamJob.trace, meaning, meaningMany,
          trace_append_done, trace_bind_append, trace_append_assoc]
  | inputs allowance =>
    cases allowance with
    | zero => rfl
    | succ allowance =>
      simpa [StreamJob.next, StreamOperation.trace, queueTrace, StreamJob.trace, meaning] using
        (input_read_effect allowance (pipelineTrace pipeline) (queueTrace pending)).symm

def Trace.consume : Trace → List Term → List Term × List Term
  | .done, remaining => ([], remaining)
  | .yield value next, remaining =>
    let (rest, unread) := next.consume remaining
    (value :: rest, unread)
  | .read onValue _, value :: remaining => (onValue value).consume remaining
  | .read _ onEOF, [] => onEOF.consume []

theorem streaming_step_matches_finite_source (job : StreamJob) (pending : List StreamJob)
    (remaining : List Term) :
    «step/5» job.filter.encode job.input (encodeStreamFilters job.pipeline)
      (Term.list (pending.map StreamJob.encode)) job.context =
      .ok ((job.next pending).encode job pending) ∧
    ((job.next pending).trace job pending).consume remaining =
      (queueTrace (job :: pending)).consume remaining := by
  exact ⟨streaming_step_evaluates job pending,
    congrArg (fun trace => Trace.consume trace remaining) (streaming_step_preserves_trace job pending)⟩

end Elixir.BeamJQ.CoreEvaluatorLawsTest
