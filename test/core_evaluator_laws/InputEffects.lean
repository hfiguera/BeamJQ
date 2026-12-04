module

public import Semantics

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core

-- A trace keeps input requests in order with values. In particular, composing
-- a pipe must leave requests to the left of a value in the trace after the
-- right-hand filter has dealt with that value.
inductive Trace where
  | done
  | yield (value : Term) (next : Trace)
  | read (value : Term → Trace) (eof : Trace)

def Trace.append : Trace → Trace → Trace
  | .done, next => next
  | .yield value rest, next => .yield value (rest.append next)
  | .read value eof, next => .read (fun item => (value item).append next) (eof.append next)

def Trace.bind : Trace → (Term → Trace) → Trace
  | .done, _ => .done
  | .yield value rest, continuation => (continuation value).append (rest.bind continuation)
  | .read value eof, continuation =>
    .read (fun item => (value item).bind continuation) (eof.bind continuation)

theorem trace_append_assoc (a b c : Trace) : (a.append b).append c = a.append (b.append c) := by
  induction a with
  | done => rfl
  | yield value tail ih => simp [Trace.append, ih]
  | read onValue eof ihValue ihEOF =>
    simp [Trace.append, ihValue, ihEOF]

theorem trace_append_done (a : Trace) : a.append .done = a := by
  induction a with
  | done => rfl
  | yield value tail ih => simp [Trace.append, ih]
  | read onValue eof ihValue ihEOF => simp [Trace.append, ihValue, ihEOF]

theorem trace_bind_append (a b : Trace) (k : Term → Trace) :
    (a.append b).bind k = (a.bind k).append (b.bind k) := by
  induction a with
  | done => rfl
  | yield value tail ih => simp [Trace.append, Trace.bind, trace_append_assoc, ih]
  | read onValue eof ihValue ihEOF => simp [Trace.append, Trace.bind, ihValue, ihEOF]

theorem trace_bind_assoc (a : Trace) (k l : Term → Trace) :
    (a.bind k).bind l = a.bind (fun value => (k value).bind l) := by
  induction a with
  | done => rfl
  | yield value tail ih => simp [Trace.bind, trace_bind_append, ih]
  | read onValue eof ihValue ihEOF => simp [Trace.bind, ihValue, ihEOF]

-- The read allowance bounds the symbolic trace for finite sources. Give
-- every inputs frame at least as much allowance as the remaining source.
def allInputs : Nat → Trace
  | 0 => .read (fun _ => .done) .done
  | allowance + 1 =>
    .read (fun value => .yield value (allInputs allowance)) .done

-- EOF resumes pending work. A successful read gives the current continuation
-- the value before asking the source for another input.
theorem input_read_effect (allowance : Nat) (k : Term → Trace) (pending : Trace) :
    ((allInputs (allowance + 1)).bind k).append pending =
      .read (fun value => (k value).append (((allInputs allowance).bind k).append pending)) pending := by
  simp [allInputs, Trace.bind, Trace.append, trace_append_assoc]

theorem input_eof_effect (allowance : Nat) (k : Term → Trace) (pending : Trace) :
    ∃ onValue, ((allInputs allowance).bind k).append pending = .read onValue pending := by
  cases allowance <;> exact ⟨_, rfl⟩

theorem input_frame_matches_effect (current pipeline pending context : Term)
    (allowance : Nat) (k : Term → Trace) (following : Trace) :
    «step/5» (.atom "inputs") current pipeline pending context =
      .ok (.tuple #[.atom "read_inputs",
        .cons (.tuple #[.atom "inputs", current, pipeline, context]) pending]) ∧
    ((allInputs (allowance + 1)).bind k).append following =
      .read (fun value => (k value).append (((allInputs allowance).bind k).append following)) following :=
  ⟨rfl, input_read_effect allowance k following⟩

end Elixir.BeamJQ.CoreEvaluatorLawsTest
