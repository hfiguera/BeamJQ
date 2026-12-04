module

public import Elixir.BeamJQ.AssignmentLawsTest
public import Elixir.BeamJQ.Evaluator.Assignment
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.AssignmentLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Evaluator.Assignment
open Elixir.BeamJQ.Evaluator.Search

def sourceState (source : Term) (fields : List (Term × Term)) : Term :=
  .map ((.atom "source", source) :: fields)

def observedUpdate (output source : Term) (fields : List (Term × Term)) : Term :=
  .tuple #[output, sourceState source fields]

def valueOutput (value : Term) : Term := Term.list [.tuple #[.atom "value", value]]
def errorTerm (error : Term) : Term := .tuple #[.atom "error", error]
def writeResult (updated deletions source : Term) : Term :=
  .tuple #[.tuple #[.atom "ok", updated, deletions], source]

private theorem reads_source (source : Term) (fields : List (Term × Term)) :
    Term.getMapKeys [.atom "source"] (sourceState source fields) = [source] := rfl

theorem update_observes_once (dispatch : Dispatcher) (scan root path deletions advance put : Term) :
    «update/6» dispatch scan root path deletions advance put =
      (dispatch.pure advance #[scan] >>= fun observation =>
        «finish_update/5» dispatch observation root path deletions put) := rfl

theorem assignment_write_preserves_source (dispatch : Dispatcher)
    (root path value deletions source put updated : Term)
    (written : dispatch.pure put #[root, path, value] = .ok (.tuple #[.atom "ok", updated])) :
    «write/6» dispatch root path value deletions source put = .ok (writeResult updated deletions source) := by
  unfold «write/6»
  rw [written, Lynx.Except.ok_bind]
  rfl

theorem assignment_write_error_preserves_source (dispatch : Dispatcher)
    (root path value deletions source put error : Term)
    (failed : dispatch.pure put #[root, path, value] = .ok (errorTerm error)) :
    «write/6» dispatch root path value deletions source put = .ok (.tuple #[errorTerm error, source]) := by
  unfold «write/6»
  rw [failed, Lynx.Except.ok_bind]
  rfl

theorem update_writes_observed_value (dispatch : Dispatcher) (scan root path deletions advance put value source : Term)
    (fields : List (Term × Term))
    (observed : dispatch.pure advance #[scan] = .ok (observedUpdate (valueOutput value) source fields)) :
    «update/6» dispatch scan root path deletions advance put =
      «write/6» dispatch root path value deletions source put := by
  rw [update_observes_once, observed, Lynx.Except.ok_bind]
  unfold «finish_update/5»
  simp only [observedUpdate, valueOutput, Term.list, reads_source]

theorem update_defers_deletion_on_exhaustion (dispatch : Dispatcher) (scan root path deletions advance put source : Term)
    (fields : List (Term × Term))
    (observed : dispatch.pure advance #[scan] = .ok (observedUpdate (.atom "halt") source fields)) :
    «update/6» dispatch scan root path deletions advance put =
      .ok (writeResult root (.cons path deletions) source) := by
  rw [update_observes_once, observed, Lynx.Except.ok_bind]
  unfold «finish_update/5»
  simp only [observedUpdate, reads_source, Lynx.Except.pure_eq_ok, writeResult]

theorem update_yields_error_and_source (dispatch : Dispatcher) (scan root path deletions advance put error source : Term)
    (fields : List (Term × Term))
    (observed : dispatch.pure advance #[scan] =
      .ok (observedUpdate (Term.list [errorTerm error]) source fields)) :
    «update/6» dispatch scan root path deletions advance put = .ok (.tuple #[errorTerm error, source]) := by
  rw [update_observes_once, observed, Lynx.Except.ok_bind]
  unfold «finish_update/5»
  simp only [observedUpdate, errorTerm, Term.list, reads_source, Lynx.Except.pure_eq_ok]
  rfl

private def testDispatch (depth : Nat) : Dispatcher :=
  Dispatcher.ofTable Erlang.program.fun_table depth

private def observer : Term := .function false "Elixir.BeamJQ.AssignmentLawsTest" "observe" 1 #[]
private def writer : Term := .function false "Elixir.BeamJQ.AssignmentLawsTest" "record_write" 3 #[]

private theorem test_observes (depth : Nat) (output source : Term) :
    (testDispatch depth).pure observer #[.tuple #[output, source]] =
      .ok (observedUpdate output source []) := by
  unfold testDispatch observer
  rw [Erlang.program.«Elixir.BeamJQ.AssignmentLawsTest:observe/1».pure]
  rfl

private theorem test_writes (depth : Nat) (root path value : Term) :
    (testDispatch depth).pure writer #[root, path, value] =
      .ok (.tuple #[.atom "ok", .tuple #[root, path, value]]) := by
  unfold testDispatch writer
  rw [Erlang.program.«Elixir.BeamJQ.AssignmentLawsTest:record_write/3».pure]
  rfl

theorem update_writes_first_law (depth : Nat) (root path value deletions source : Term) :
    Lynx.apply «update_writes_first_value:ensures/5» Erlang.program.fun_table depth root path value deletions source =
      .ok Term.true := by
  have updated := (update_writes_observed_value (testDispatch depth) _ root path deletions observer writer _ _ _
    (test_observes depth (valueOutput value) source)).trans
    (assignment_write_preserves_source _ _ _ _ _ _ _ _ (test_writes depth root path value))
  unfold Lynx.apply «update_writes_first_value:ensures/5»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («update/6» (testDispatch depth) (.tuple #[valueOutput value, source])
    root path deletions observer writer >>= _) = _
  rw [updated, Lynx.Except.ok_bind]
  simp [writeResult, Erlang.erlang.«=:=/2»]

theorem empty_update_law (depth : Nat) (root path deletions source : Term) :
    Lynx.apply «empty_update_defers_deletion:ensures/4» Erlang.program.fun_table depth root path deletions source =
      .ok Term.true := by
  have updated := update_defers_deletion_on_exhaustion (testDispatch depth) _ root path deletions observer writer _ _
    (test_observes depth (.atom "halt") source)
  unfold Lynx.apply «empty_update_defers_deletion:ensures/4»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («update/6» (testDispatch depth) (.tuple #[.atom "halt", source]) root path deletions observer writer >>= _) = _
  rw [updated, Lynx.Except.ok_bind]
  simp [writeResult, Erlang.erlang.«=:=/2»]

theorem update_error_law (depth : Nat) (root path deletions error source : Term) :
    Lynx.apply «update_preserves_error_and_source:ensures/5» Erlang.program.fun_table depth root path deletions error source =
      .ok Term.true := by
  have updated := update_yields_error_and_source (testDispatch depth) _ root path deletions observer writer error source _
    (test_observes depth (Term.list [errorTerm error]) source)
  unfold Lynx.apply «update_preserves_error_and_source:ensures/5»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («update/6» (testDispatch depth) (.tuple #[Term.list [errorTerm error], source])
    root path deletions observer writer >>= _) = _
  rw [updated, Lynx.Except.ok_bind]
  simp [errorTerm, Erlang.erlang.«=:=/2»]

end Elixir.BeamJQ.AssignmentLawsTest
