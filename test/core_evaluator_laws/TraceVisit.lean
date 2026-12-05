module

public import Map

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)

-- For each yielded value, finish its continuation with the current
-- source before resuming backtracking. Only a read changes the source.
def visitTrace (next : Term → List Term → List Term × List Term) :
    Trace → List Term → List Term × List Term
  | .done, source => ([], source)
  | .yield value rest, source =>
    let (outputs, remaining) := next value source
    let (later, unread) := visitTrace next rest remaining
    (outputs ++ later, unread)
  | .read _ onEOF, [] => visitTrace next onEOF []
  | .read onValue _, value :: remaining => visitTrace next (onValue value) remaining

theorem bind_threads_source (trace : Trace) (next : Term → Trace) (source : List Term) :
    (trace.bind next).consume source =
      visitTrace (fun value input => (next value).consume input) trace source := by
  induction trace generalizing source with
  | done => rfl
  | yield value rest ih =>
    rw [Trace.bind, append_threads_source, visitTrace]
    simp [ih]
  | read onValue onEOF ihValue ihEOF =>
    cases source with
    | nil => exact ihEOF []
    | cons value rest => exact ihValue value rest

theorem visit_results (values : List Term) (source : List Term) (outputs : Term → List Term) :
    visitTrace (fun value input => (outputs value, input)) (elementTrace values) source =
      (values.flatMap outputs, source) := by
  induction values with
  | nil => rfl
  | cons value rest ih => simp [elementTrace, visitTrace, ih]

end Elixir.BeamJQ.CoreEvaluatorLawsTest
