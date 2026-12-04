module

public import InputEffects
public import Truth

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core

inductive StreamFilter where
  | identity
  | literal (value : Term)
  | boolean (negate : Bool)
  | empty
  | inputs (allowance : Nat)
  | comma (filters : List StreamFilter)
  | pipe (left right : StreamFilter)
  | conditional (condition yes no : StreamFilter)
  | branch (yes no : StreamFilter) (original : Term)

mutual
  def StreamFilter.encode : StreamFilter → Term
    | .identity => .atom "identity"
    | .literal value => .tuple #[.atom "literal", value]
    | .boolean negate => truthFilter negate
    | .empty => .atom "empty"
    | .inputs _ => .atom "inputs"
    | .comma filters => .tuple #[.atom "comma", encodeStreamFilters filters]
    | .pipe left right => .tuple #[.atom "pipe", left.encode, right.encode]
    | .conditional condition yes no => .tuple #[.atom "conditional", condition.encode, yes.encode, no.encode]
    | .branch yes no original => .tuple #[.atom "condition_result", yes.encode, no.encode, original]

  def encodeStreamFilters : List StreamFilter → Term
    | [] => .nil
    | first :: rest => .cons first.encode (encodeStreamFilters rest)
end

mutual
  def meaning : StreamFilter → Term → Trace
    | .identity, value => .yield value .done
    | .literal value, _ => .yield value .done
    | .boolean negate, value => .yield (truthResult negate value) .done
    | .empty, _ => .done
    | .inputs allowance, _ => allInputs allowance
    | .comma branches, input => meaningMany branches input
    | .pipe left right, input => (meaning left input).bind (meaning right)
    | .conditional condition yes no, input =>
      (meaning condition input).bind fun test =>
        if jqTruthy test then meaning yes input else meaning no input
    | .branch yes no original, test =>
      if jqTruthy test then meaning yes original else meaning no original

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
  | subexpression (next : StreamJob)
  | readInputs (allowance : Nat)

def StreamJob.next (job : StreamJob) (pending : List StreamJob) : StreamOperation :=
  match job.filter with
  | .identity => .emit job.input
  | .literal value => .emitChanged value
  | .boolean negate => .emit (truthResult negate job.input)
  | .empty => .advance
  | .inputs allowance => .readInputs allowance
  | .pipe left right => .evaluate {job with filter := left, pipeline := right :: job.pipeline} pending
  | .conditional condition yes no =>
    .subexpression {job with filter := condition, pipeline := .branch yes no job.input :: job.pipeline}
  | .branch yes no input =>
    .evaluate {job with filter := if jqTruthy job.input then yes else no, input := input} pending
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
  | .subexpression next =>
    .tuple #[.atom "subexpression", next.filter.encode, next.input, encodeStreamFilters next.pipeline]
  | .readInputs allowance =>
    let remaining := {job with filter := .inputs (allowance - 1)}
    .tuple #[.atom "read_inputs", Term.list ((remaining :: pending).map StreamJob.encode)]

def StreamOperation.trace (job : StreamJob) (pending : List StreamJob) : StreamOperation → Trace
  | .advance => queueTrace pending
  | .emit value | .emitChanged value => (pipelineTrace job.pipeline value).append (queueTrace pending)
  | .evaluate next following => queueTrace (next :: following)
  | .subexpression next => queueTrace (next :: pending)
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
  | boolean negate => exact core_truth_operation negate input _ _ context
  | branch yes no original =>
    simp only [StreamFilter.encode, StreamJob.next, StreamOperation.encode]
    rw [core_selects_branch]
    cases jqTruthy input <;> rfl
  | _ => rfl

theorem streaming_step_preserves_trace (job : StreamJob) (pending : List StreamJob) :
    (job.next pending).trace job pending = queueTrace (job :: pending) := by
  rcases job with ⟨filter, input, pipeline, context⟩
  cases filter with
  | identity | literal | boolean | empty =>
    simp [StreamJob.next, StreamOperation.trace, queueTrace, StreamJob.trace, meaning,
      Trace.bind, Trace.append, trace_append_done]
  | pipe left right =>
    simp [StreamJob.next, StreamOperation.trace, queueTrace, StreamJob.trace, meaning,
      pipelineTrace, trace_bind_assoc]
  | conditional condition yes no =>
    simp [StreamJob.next, StreamOperation.trace, queueTrace, StreamJob.trace, meaning,
      pipelineTrace, trace_bind_assoc]
  | branch yes no original =>
    cases test : jqTruthy input <;>
      simp [StreamJob.next, StreamOperation.trace, queueTrace, StreamJob.trace, meaning, test]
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
