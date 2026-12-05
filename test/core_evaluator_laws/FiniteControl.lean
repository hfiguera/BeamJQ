module

public import Streaming
public import Elixir.BeamJQ.CoreEvaluatorLawsTest

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core
open Erlang.erlang

theorem halt_clears_pending_law (current pipeline pending context source : Term) :
    «halt_clears_pending_and_stops_source:ensures/5» current pipeline pending context source =
      .ok Term.true := by
  have updated : «stop/2» (.atom "halt")
      (.map [(.atom "scope", context), (.atom "pending", pending), (.atom "source", source)]) =
        .ok (.tuple #[Term.list [.atom "halt"], .map [(.atom "pending", .nil),
          (.atom "source", .tuple #[.atom "stopped", source]), (.atom "scope", context),
          (.atom "pending", pending), (.atom "source", source)]]) := rfl
  unfold «halt_clears_pending_and_stops_source:ensures/5»
  have action : «step/5» (.atom "halt") current pipeline pending context = .ok (.atom "halt") := rfl
  have observed : Term.getMapKeys [.atom "pending", .atom "scope", .atom "source"]
      (.map [(.atom "pending", .nil), (.atom "source", .tuple #[.atom "stopped", source]),
        (.atom "scope", context), (.atom "pending", pending), (.atom "source", source)]) =
          [.nil, context, .tuple #[.atom "stopped", source]] := rfl
  simp [action, updated, observed, «=:=/2»]

inductive ControlEvent where
  | emit (value : Term)
  | raiseError (value : Term)
  | halt

def singleRead (eof : Term) (source : List Term) : ControlEvent × List Term :=
  match source with
  | [] => (.raiseError eof, [])
  | first :: rest => (.emit first, rest)

-- A normal read resumes the original pending jobs, passing the read or EOF
-- event to the active continuation first. Halt never runs that continuation.
def runControl (action : Term) (pending source : List Term) :
    Option (ControlEvent × List Term × List Term) :=
  match action with
  | .tuple #[.atom "read_input", eof] =>
    let (event, remaining) := singleRead eof source
    some (event, pending, remaining)
  | .atom "halt" => some (.halt, [], source)
  | _ => none

def breakValue : Term := .bitstring "break".toUTF8 0 (Term.Bitstring.valid_aligned _)

theorem input_reads_head (current pipeline context head : Term) (pending rest : List Term) :
    («step/5» (.atom "input") current pipeline (Term.list pending) context).map
      (fun action => runControl action pending (head :: rest)) = .ok (some (.emit head, pending, rest)) :=
  rfl

theorem input_exhaustion_raises (current pipeline context : Term) (pending : List Term) :
    («step/5» (.atom "input") current pipeline (Term.list pending) context).map
      (fun action => runControl action pending []) =
        .ok (some (.raiseError breakValue, pending, [])) :=
  rfl

theorem halt_requests_no_read (current pipeline context : Term) (pending source : List Term) :
    («step/5» (.atom "halt") current pipeline (Term.list pending) context).map
      (fun action => runControl action pending source) = .ok (some (.halt, [], source)) :=
  rfl

end Elixir.BeamJQ.CoreEvaluatorLawsTest
