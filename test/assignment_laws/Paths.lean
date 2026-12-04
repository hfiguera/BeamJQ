module

public import Assignment

@[expose] public section

namespace Elixir.BeamJQ.AssignmentLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Evaluator.Assignment

def withSource (source previous : Term) (fields : List (Term × Term)) : Term :=
  sourceState source ((.atom "source", previous) :: fields)

private theorem paths_done (dispatch : Dispatcher) (scan root operation deletions advance edit source : Term)
    (fields : List (Term × Term))
    (observed : dispatch.pure advance #[scan] = .ok (observedUpdate (.atom "halt") source fields)) :
    «apply_paths/6» dispatch scan root operation deletions advance edit = .ok (writeResult root deletions source) := by
  conv => lhs; unfold «apply_paths/6»
  rw [observed, Lynx.Except.ok_bind]
  rfl

private def resumeEdit (dispatch : Dispatcher) (operation advance edit previous : Term)
    (fields : List (Term × Term)) : Term → Except Lynx.Exception Term
  | .tuple ⟨[.tuple ⟨[.atom "ok", root, deferred]⟩, source]⟩ =>
    «apply_paths/6» dispatch (withSource source previous fields) root operation deferred advance edit
  | failed => .ok failed

private theorem observes_path_edit (dispatch : Dispatcher)
    (scan root operation deletions advance edit path previous : Term) (fields : List (Term × Term))
    (observed : dispatch.pure advance #[scan] = .ok (observedUpdate (valueOutput path) previous fields)) :
    «apply_paths/6» dispatch scan root operation deletions advance edit =
      (dispatch.pure edit #[root, path, operation, deletions, sourceState previous fields] >>=
        resumeEdit dispatch operation advance edit previous fields) := by
  conv => lhs; unfold «apply_paths/6»
  rw [observed, Lynx.Except.ok_bind]
  rfl

theorem paths_resume_with_source (dispatch : Dispatcher)
    (scan root operation deletions advance edit path previous updated deferred source : Term)
    (fields : List (Term × Term))
    (observed : dispatch.pure advance #[scan] = .ok (observedUpdate (valueOutput path) previous fields))
    (applied : dispatch.pure edit #[root, path, operation, deletions, sourceState previous fields] =
      .ok (writeResult updated deferred source)) :
    «apply_paths/6» dispatch scan root operation deletions advance edit =
      «apply_paths/6» dispatch (withSource source previous fields) updated operation deferred advance edit := by
  rw [observes_path_edit _ _ _ _ _ _ _ _ _ _ observed, applied, Lynx.Except.ok_bind]
  rfl

private theorem paths_propagate_source_error (dispatch : Dispatcher)
    (scan root operation deletions advance edit error source : Term) (fields : List (Term × Term))
    (observed : dispatch.pure advance #[scan] =
      .ok (observedUpdate (Term.list [errorTerm error]) source fields)) :
    «apply_paths/6» dispatch scan root operation deletions advance edit = .ok (.tuple #[errorTerm error, source]) := by
  conv => lhs; unfold «apply_paths/6»
  rw [observed, Lynx.Except.ok_bind]
  rfl

private theorem paths_propagate_edit_error (dispatch : Dispatcher)
    (scan root operation deletions advance edit path previous error source : Term) (fields : List (Term × Term))
    (observed : dispatch.pure advance #[scan] = .ok (observedUpdate (valueOutput path) previous fields))
    (applied : dispatch.pure edit #[root, path, operation, deletions, sourceState previous fields] =
      .ok (.tuple #[errorTerm error, source])) :
    «apply_paths/6» dispatch scan root operation deletions advance edit = .ok (.tuple #[errorTerm error, source]) := by
  rw [observes_path_edit _ _ _ _ _ _ _ _ _ _ observed, applied, Lynx.Except.ok_bind]
  rfl

inductive PathRun (dispatch : Dispatcher) (advance edit operation : Term) :
    Term → Term → Term → List Term → Term → Prop
  | halt {scan root deletions source : Term} {fields : List (Term × Term)}
      (observed : dispatch.pure advance #[scan] = .ok (observedUpdate (.atom "halt") source fields)) :
      PathRun dispatch advance edit operation scan root deletions [] (writeResult root deletions source)
  | pathError {scan root deletions error source : Term} {fields : List (Term × Term)}
      (observed : dispatch.pure advance #[scan] =
        .ok (observedUpdate (Term.list [errorTerm error]) source fields)) :
      PathRun dispatch advance edit operation scan root deletions [] (.tuple #[errorTerm error, source])
  | editError {scan root deletions path previous error source : Term} {fields : List (Term × Term)}
      (observed : dispatch.pure advance #[scan] = .ok (observedUpdate (valueOutput path) previous fields))
      (applied : dispatch.pure edit #[root, path, operation, deletions, sourceState previous fields] =
        .ok (.tuple #[errorTerm error, source])) :
      PathRun dispatch advance edit operation scan root deletions [path] (.tuple #[errorTerm error, source])
  | next {scan root deletions path previous updated deferred source final : Term}
      {fields : List (Term × Term)} {later : List Term}
      (observed : dispatch.pure advance #[scan] = .ok (observedUpdate (valueOutput path) previous fields))
      (applied : dispatch.pure edit #[root, path, operation, deletions, sourceState previous fields] =
        .ok (writeResult updated deferred source))
      (rest : PathRun dispatch advance edit operation (withSource source previous fields) updated deferred later final) :
      PathRun dispatch advance edit operation scan root deletions (path :: later) final

theorem follows_paths_in_order (dispatch : Dispatcher) (advance edit operation scan root deletions final : Term)
    (paths : List Term) (run : PathRun dispatch advance edit operation scan root deletions paths final) :
    «apply_paths/6» dispatch scan root operation deletions advance edit = .ok final := by
  induction run with
  | halt observed => exact paths_done _ _ _ _ _ _ _ _ _ observed
  | pathError observed => exact paths_propagate_source_error _ _ _ _ _ _ _ _ _ _ observed
  | editError observed applied => exact paths_propagate_edit_error _ _ _ _ _ _ _ _ _ _ _ _ observed applied
  | next observed applied _ ih =>
    rw [paths_resume_with_source _ _ _ _ _ _ _ _ _ _ _ _ _ observed applied]
    exact ih

private def testDispatch (depth : Nat) : Dispatcher :=
  Dispatcher.ofTable Erlang.program.fun_table depth

private def nextPath : Term := .function false "Elixir.BeamJQ.AssignmentLawsTest" "next_path" 1 #[]
private def recordEdit : Term := .function false "Elixir.BeamJQ.AssignmentLawsTest" "record_edit" 5 #[]

theorem paths_resume_law (depth : Nat) (root deletions : Term) :
    Lynx.apply «assignments_resume_each_path_with_the_new_source:ensures/2» Erlang.program.fun_table depth root deletions =
      .ok Term.true := by
  let left := Term.atom "left"
  let right := Term.atom "right"
  let done := Term.atom "done"
  let operation := Term.atom "update"
  let dispatcher := testDispatch depth
  let leftRoot := Term.cons left root
  let leftDeletions := Term.cons left deletions
  have readsLeft : dispatcher.pure nextPath #[sourceState left []] =
      .ok (observedUpdate (valueOutput left) left []) := by
    unfold dispatcher testDispatch nextPath
    rw [Erlang.program.«Elixir.BeamJQ.AssignmentLawsTest:next_path/1».pure]
    rfl
  have editsLeft : dispatcher.pure recordEdit #[root, left, operation, deletions, sourceState left []] =
      .ok (writeResult leftRoot leftDeletions right) := by
    unfold dispatcher testDispatch recordEdit
    rw [Erlang.program.«Elixir.BeamJQ.AssignmentLawsTest:record_edit/5».pure]
    rfl
  have readsRight : dispatcher.pure nextPath #[withSource right left []] =
      .ok (observedUpdate (valueOutput right) right []) := by
    unfold dispatcher testDispatch nextPath
    rw [Erlang.program.«Elixir.BeamJQ.AssignmentLawsTest:next_path/1».pure]
    rfl
  have editsRight : dispatcher.pure recordEdit #[leftRoot, right, operation, leftDeletions, sourceState right []] =
      .ok (writeResult (.cons right leftRoot) (.cons right leftDeletions) done) := by
    unfold dispatcher testDispatch recordEdit
    rw [Erlang.program.«Elixir.BeamJQ.AssignmentLawsTest:record_edit/5».pure]
    rfl
  have readsEnd : dispatcher.pure nextPath #[withSource done right []] =
      .ok (observedUpdate (.atom "halt") done []) := by
    unfold dispatcher testDispatch nextPath
    rw [Erlang.program.«Elixir.BeamJQ.AssignmentLawsTest:next_path/1».pure]
    rfl
  have batch : PathRun dispatcher nextPath recordEdit operation (sourceState left []) root deletions [left, right]
      (writeResult (.cons right leftRoot) (.cons right leftDeletions) done) :=
    .next readsLeft editsLeft (.next readsRight editsRight (.halt readsEnd))
  have result := follows_paths_in_order _ _ _ _ _ _ _ _ _ batch
  unfold Lynx.apply «assignments_resume_each_path_with_the_new_source:ensures/2»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («apply_paths/6» dispatcher (sourceState left []) root operation deletions nextPath recordEdit >>= _) = _
  rw [result, Lynx.Except.ok_bind]
  simp [writeResult, right, leftRoot, leftDeletions, left, done, Erlang.erlang.«=:=/2»]

end Elixir.BeamJQ.AssignmentLawsTest
