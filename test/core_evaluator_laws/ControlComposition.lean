module

public import FiniteControl
public import FiniteSource

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core
open Erlang.erlang

theorem raise_transition_law (filter current pipeline pending context : Term) :
    «raise_schedules_payload_before_error:ensures/5» filter current pipeline pending context =
      .ok Term.true := by
  simp [«raise_schedules_payload_before_error:ensures/5», «step/5», «=:=/2»]

inductive Terminal where
  | exhausted
  | failed (payload : Term)
  | stopped

structure Observation where
  outputs : List Term
  terminal : Terminal
  unread : List Term

def Observation.prepend (values : List Term) (result : Observation) : Observation :=
  {result with outputs := values ++ result.outputs}

def Observation.resume (result : Observation) (next : List Term → Observation) : Observation :=
  match result.terminal with
  | .exhausted => (next result.unread).prepend result.outputs
  | .failed _ | .stopped => result

inductive ControlTrace where
  | done
  | yield (value : Term) (rest : ControlTrace)
  | read (onValue : Term → ControlTrace) (onEOF : ControlTrace)
  | fail (payload : Term)
  | halt

def ControlTrace.append : ControlTrace → ControlTrace → ControlTrace
  | .done, next => next
  | .yield value rest, next => .yield value (rest.append next)
  | .read yes no, next => .read (fun value => (yes value).append next) (no.append next)
  | .fail payload, _ => .fail payload
  | .halt, _ => .halt

def ControlTrace.bind : ControlTrace → (Term → ControlTrace) → ControlTrace
  | .done, _ => .done
  | .yield value rest, pipe => (pipe value).append (rest.bind pipe)
  | .read yes no, pipe => .read (fun value => (yes value).bind pipe) (no.bind pipe)
  | .fail payload, _ => .fail payload
  | .halt, _ => .halt

def ControlTrace.handle : ControlTrace → (Term → ControlTrace) → ControlTrace
  | .done, _ => .done
  | .yield value rest, handler => .yield value (rest.handle handler)
  | .read yes no, handler => .read (fun value => (yes value).handle handler) (no.handle handler)
  | .fail payload, handler => handler payload
  | .halt, _ => .halt

def ControlTrace.ofStream : Trace → ControlTrace
  | .done => .done
  | .yield value rest => .yield value (ControlTrace.ofStream rest)
  | .read yes no => .read (fun value => ControlTrace.ofStream (yes value)) (ControlTrace.ofStream no)

def ControlTrace.observe : ControlTrace → List Term → Observation
  | .done, source => ⟨[], .exhausted, source⟩
  | .yield value rest, source => (rest.observe source).prepend [value]
  | .read _ no, [] => no.observe []
  | .read yes _, value :: rest => (yes value).observe rest
  | .fail payload, source => ⟨[], .failed payload, source⟩
  | .halt, source => ⟨[], .stopped, source⟩

theorem control_observe_append (first rest : ControlTrace) (source : List Term) :
    (first.append rest).observe source =
      (first.observe source).resume rest.observe := by
  induction first generalizing source with
  | done =>
    simp [ControlTrace.append, ControlTrace.observe, Observation.resume, Observation.prepend]
  | yield value tail ih =>
    simp only [ControlTrace.append, ControlTrace.observe, ih]
    cases outcome : tail.observe source with
    | mk outputs terminal unread =>
      cases terminal <;> simp [Observation.resume, Observation.prepend]
  | read yes no ihYes ihNo =>
    cases source with
    | nil => exact ihNo []
    | cons value rest => exact ihYes value rest
  | fail | halt => rfl

theorem control_append_assoc (first second third : ControlTrace) :
    (first.append second).append third = first.append (second.append third) := by
  induction first with
  | done | fail | halt => rfl
  | yield value tail ih => simp [ControlTrace.append, ih]
  | read yes no ihYes ihNo => simp [ControlTrace.append, ihYes, ihNo]

-- Run the body with its error handler installed. Delivery runs in the outer
-- continuation. An error or halt there bypasses this handler and its body.
def runProtected (pipe handler : Term → ControlTrace) (pending : ControlTrace) :
    ControlTrace → List Term → Observation
  | .done, source => pending.observe source
  | .yield value rest, source =>
    ((pipe value).observe source).resume (runProtected pipe handler pending rest)
  | .read _ no, [] => runProtected pipe handler pending no []
  | .read yes _, input :: rest => runProtected pipe handler pending (yes input) rest
  | .fail payload, source => (((handler payload).bind pipe).observe source).resume pending.observe
  | .halt, source => ⟨[], .stopped, source⟩

theorem protected_observation (body : ControlTrace) (pipe handler : Term → ControlTrace)
    (pending : ControlTrace) (source : List Term) :
    runProtected pipe handler pending body source =
      (((body.handle handler).bind pipe).append pending).observe source := by
  induction body generalizing source with
  | done | halt => rfl
  | fail payload => exact (control_observe_append _ _ _).symm
  | yield value rest ih =>
    simp only [runProtected, ControlTrace.handle, ControlTrace.bind, control_append_assoc,
      control_observe_append]
    unfold Observation.resume
    cases (pipe value).observe source with
    | mk outputs terminal unread =>
      cases terminal <;> simp [ih, Observation.prepend]
  | read yes no ihYes ihNo =>
    cases source with
    | nil => exact ihNo []
    | cons value rest => exact ihYes value rest

inductive ControlFilter where
  | core (filter : StreamFilter)
  | input
  | raiseCurrent
  | halt
  | comma (first second : ControlFilter)
  | pipe (left right : ControlFilter)
  | attempt (body handler : ControlFilter)

def ControlFilter.trace : ControlFilter → Term → ControlTrace
  | .core filter, current => ControlTrace.ofStream (meaning filter current)
  | .input, _ => .read (fun value => .yield value .done) (.fail breakValue)
  | .raiseCurrent, payload => .fail payload
  | .halt, _ => .halt
  | .comma first second, current => (first.trace current).append (second.trace current)
  | .pipe left right, current => (left.trace current).bind right.trace
  | .attempt body handler, current => (body.trace current).handle handler.trace

theorem resolved_handler_preserves_output_and_unread (body pipe handler pending : ControlFilter)
    (input : Term) (source : List Term) :
    runProtected pipe.trace handler.trace (pending.trace input) (body.trace input) source =
      ((ControlFilter.comma (.pipe (.attempt body handler) pipe) pending).trace input).observe source :=
  protected_observation _ _ _ _ _

theorem exhausted_input_does_not_lose_catch_outputs (input : Term) :
    ((ControlFilter.comma (.attempt .input (.core .identity)) (.core .identity)).trace input).observe [] =
      ⟨[breakValue, input], .exhausted, []⟩ := rfl

theorem halt_skips_handler_and_leaves_source (input : Term) (source : List Term) :
    ((ControlFilter.comma (.attempt .halt .input) .input).trace input).observe source =
      ⟨[], .stopped, source⟩ := rfl

theorem ordinary_control_preserves_stream_observation (trace : Trace) (source : List Term) :
    (ControlTrace.ofStream trace).observe source =
      let (values, unread) := trace.consume source
      ⟨values, .exhausted, unread⟩ := by
  induction trace generalizing source with
  | done => rfl
  | yield value rest ih =>
    simp only [ControlTrace.ofStream, ControlTrace.observe, Trace.consume, ih]
    cases rest.consume source
    rfl
  | read yes no ihYes ihNo =>
    cases source with
    | nil => exact ihNo []
    | cons value rest => exact ihYes value rest

theorem finite_scheduler_embeds_into_control (config : Configuration) :
    (ControlTrace.ofStream (queueTrace config.jobs)).observe config.source =
      let (values, unread) := execute config
      ⟨values, .exhausted, unread⟩ := by
  rw [finite_source_correct]
  exact ordinary_control_preserves_stream_observation _ _

end Elixir.BeamJQ.CoreEvaluatorLawsTest
