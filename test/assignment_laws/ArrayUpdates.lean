module

public import Paths
public import Elixir.BeamJQ.Evaluator.Core
public import Elixir.BeamJQ.Resolver

@[expose] public section

namespace Elixir.BeamJQ.AssignmentLawsTest

open Lynx (Term Dispatcher)
open Elixir.BeamJQ.Evaluator.Assignment
open Elixir.BeamJQ.Evaluator.Core

theorem map_values_lowering_law (filter : Term) :
    «map_values_resolves_to_iteration_updates:ensures/1» filter = .ok Term.true := by
  simp [«map_values_resolves_to_iteration_updates:ensures/1», Elixir.BeamJQ.Resolver.«map_values_filter/1»,
    Erlang.erlang.«=:=/2»]

-- A path generator may resume arbitrarily many times after empty updates.
-- Each queued removal extends the deletion list while passing the same root.
inductive DeferredPrefix (d : Dispatcher) (advance edit operation root : Term) :
    Term → Term → List Term → Term → Term → Prop
  | done {scan deletions : Term} :
      DeferredPrefix d advance edit operation root scan deletions [] scan deletions
  | next {scan deletions path previous source finalScan finalDeletions : Term}
      {fields : List (Term × Term)} {rest : List Term}
      (observed : d.pure advance #[scan] = .ok (observedUpdate (valueOutput path) previous fields))
      (deferred : d.pure edit #[root, path, operation, deletions, sourceState previous fields] =
        .ok (writeResult root (.cons path deletions) source))
      (later : DeferredPrefix d advance edit operation root (withSource source previous fields)
        (.cons path deletions) rest finalScan finalDeletions) :
      DeferredPrefix d advance edit operation root scan deletions (path :: rest) finalScan finalDeletions

theorem deferred_paths_keep_the_original_root (d : Dispatcher) (advance edit operation root scan deletions : Term)
    (paths : List Term) (finalScan finalDeletions : Term)
    (seen : DeferredPrefix d advance edit operation root scan deletions paths finalScan finalDeletions) :
    «apply_paths/6» d scan root operation deletions advance edit =
      «apply_paths/6» d finalScan root operation finalDeletions advance edit ∧
    finalDeletions = paths.reverse.foldr Term.cons deletions := by
  induction seen with
  | done => exact ⟨rfl, rfl⟩
  | next observed deferred _ ih =>
    constructor
    · rw [paths_resume_with_source _ _ _ _ _ _ _ _ _ _ _ _ _ observed deferred]
      exact ih.1
    · rw [ih.2]
      simp [List.reverse_cons, List.foldr_append]

theorem next_index_law (depth : Nat) (first second third rest source pipeline pending context : Term) :
    Lynx.apply «map_values_empty_update_preserves_the_next_index:ensures/8» Erlang.program.fun_table depth
      first second third rest source pipeline pending context = .ok Term.true := by
  let d := Dispatcher.ofTable Erlang.program.fun_table depth
  let observer := Term.function false "Elixir.BeamJQ.AssignmentLawsTest" "observe" 1 #[]
  let writer := Term.function false "Elixir.BeamJQ.AssignmentLawsTest" "record_write" 3 #[]
  let root := Term.tuple #[.atom "array", .cons first (.cons second (.cons third rest))]
  let path := Term.list [.integer 0]
  let scan := Term.tuple #[.atom "halt", source]
  have returned : d.pure observer #[scan] = .ok (observedUpdate (.atom "halt") source []) := by
    unfold d observer
    rw [Erlang.program.«Elixir.BeamJQ.AssignmentLawsTest:observe/1».pure]
    rfl
  have deferred := update_defers_deletion_on_exhaustion d scan root path .nil observer writer source [] returned
  unfold Lynx.apply «map_values_empty_update_preserves_the_next_index:ensures/8»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  unfold d scan root path observer writer at deferred
  rw [deferred, Lynx.Except.ok_bind]
  simp [writeResult, «array_item/5», Erlang.erlang.«=:=/2»]

end Elixir.BeamJQ.AssignmentLawsTest
