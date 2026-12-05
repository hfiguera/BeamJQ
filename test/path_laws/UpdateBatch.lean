module

public import LiteralBatch

@[expose] public section

namespace Elixir.BeamJQ.PathLawsTest

open Lynx (Dispatcher Exception Term)
open Elixir.BeamJQ.Evaluator.Assignment
open Elixir.BeamJQ.Path
open Erlang.erlang

inductive UpdateOutput
  | empty | current | value (value : Term) | error (error : Term)

def valueEvent (value : Term) : Term :=
  .list [.tuple #[.atom "value", value]]

def errorTerm (error : Term) : Term := .tuple #[.atom "error", error]

def encodeTarget (target : Term × UpdateOutput) : Term :=
  .tuple #[target.1, match target.2 with
    | .empty => .atom "halt"
    | .current => .atom "current"
    | .value value => valueEvent value
    | .error error => .list [errorTerm error]]

def continued (root deletions source : Term) : Term :=
  .tuple #[.tuple #[.atom "ok", root, deletions], source]

def stopped (error source : Term) : Term :=
  .tuple #[errorTerm error, source]

def writeObserved (root path value deletions source : Term) : Except Exception Term := do
  match ← «set/3» root path value with
  | .tuple ⟨[.atom "ok", updated]⟩ => .ok (continued updated deletions source)
  | .tuple ⟨[.atom "error", error]⟩ => .ok (stopped error source)
  | other => .error (.error (.tuple #[.atom "case_clause", other]))

def applyObserved (root path deletions source : Term) (output : UpdateOutput) :
    Except Exception Term := do
  match ← «get/2» root path with
  | .tuple ⟨[.atom "ok", current]⟩ =>
    match output with
    | .empty => .ok (continued root (.cons path deletions) source)
    | .current => writeObserved root path current deletions source
    | .value value => writeObserved root path value deletions source
    | .error error => .ok (stopped error source)
  | .tuple ⟨[.atom "error", error]⟩ => .ok (stopped error source)
  | other => .error (.error (.tuple #[.atom "case_clause", other]))

def updateMode : Term := .atom "update"
def editObservedTarget : Term :=
  .function false "Elixir.BeamJQ.PathLawsTest" "update_observed_target" 5 #[]

private theorem update_reads_then_edits (depth : Nat) (root path deletions unread : Term)
    (output : UpdateOutput) (remaining : List Term) (history : List (Term × Term)) :
    (Dispatcher.ofTable Erlang.program.fun_table (depth + 2)).pure editObservedTarget
      #[root, encodeTarget (path, output), updateMode, deletions, batchScan remaining unread history] =
      applyObserved root path deletions (batchSource remaining unread) output := by
  unfold editObservedTarget
  rw [Erlang.program.«Elixir.BeamJQ.PathLawsTest:update_observed_target/5».pure]
  unfold «update_observed_target/5» «update_path/6» applyObserved
  change («get/2» root path >>= _) = («get/2» root path >>= _)
  congr 1
  funext result
  have sourceLookup : Term.getMapKeys [.atom "source"]
      (.map [(.atom "source", (sourceBinding remaining unread).snd)]) = [batchSource remaining unread] := rfl
  split
  next current =>
    cases output <;>
      simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
        Erlang.program.«Elixir.BeamJQ.PathLawsTest:-update_observed_target/5-fun-0-/1».pure,
        «-update_observed_target/5-fun-0-/3», «observed_output/2», valueEvent, errorTerm,
        «update/6», Elixir.BeamJQ.Evaluator.Search.«first/2»,
        Erlang.program.«Elixir.BeamJQ.PathLawsTest:observation/1».pure, «observation/1»,
        «finish_update/5», «write/6», Erlang.program.«Elixir.BeamJQ.Path:set/3».pure, sourceLookup]
    all_goals try rfl
    all_goals
      unfold writeObserved «Elixir.BeamJQ.Path:set/3»
      congr 1
      funext written
      split
      next => rfl
      next => rfl
      next _ noOk noError =>
        split
        next value => exact (noOk value rfl).elim
        next error => exact (noError error rfl).elim
        next => rfl
  next => rfl
  next _ noOk noError =>
    split
    next value => exact (noOk value rfl).elim
    next error => exact (noError error rfl).elim
    next => rfl

inductive ObservedBatch (unread : Term) : Term → Term → List (Term × UpdateOutput) → Term → Prop
  | halt (root deletions : Term) : ObservedBatch unread root deletions [] (finishedBatch root deletions unread)
  | next {root path deletions updated deferred result : Term} {output : UpdateOutput}
      {rest : List (Term × UpdateOutput)}
      (edit : applyObserved root path deletions (batchSource (rest.map encodeTarget) unread) output =
        .ok (continued updated deferred (batchSource (rest.map encodeTarget) unread)))
      (remaining : ObservedBatch unread updated deferred rest result) :
      ObservedBatch unread root deletions ((path, output) :: rest) result
  | failed {root path deletions error : Term} {output : UpdateOutput} {rest : List (Term × UpdateOutput)}
      (edit : applyObserved root path deletions (batchSource (rest.map encodeTarget) unread) output =
        .ok (stopped error (batchSource (rest.map encodeTarget) unread))) :
      ObservedBatch unread root deletions ((path, output) :: rest)
        (failedBatch error (rest.map encodeTarget) unread)

theorem observed_batch_follows_updates (depth : Nat) {unread root deletions result : Term}
    {targets : List (Term × UpdateOutput)} (trace : ObservedBatch unread root deletions targets result)
    (history : List (Term × Term)) :
    «apply_paths/6» (Dispatcher.ofTable Erlang.program.fun_table (depth + 2))
      (batchScan (targets.map encodeTarget) unread history)
      root updateMode deletions readBatchTarget editObservedTarget = .ok result := by
  induction trace generalizing history with
  | halt root deletions =>
    rw [«apply_paths/6».eq_def, read_target, Lynx.Except.ok_bind]
    rfl
  | next edited _ ih =>
    rw [«apply_paths/6».eq_def, read_target, Lynx.Except.ok_bind]
    change ((Dispatcher.ofTable Erlang.program.fun_table (depth + 2)).pure editObservedTarget
      #[_, encodeTarget (_, _), _, _, _] >>= _) = _
    rw [update_reads_then_edits, edited]
    simp only [continued, Lynx.Except.ok_bind, scan_is_map, Lynx.Except.guard_ok, Term.true, set_scan_source]
    apply ih
  | failed edited =>
    rw [«apply_paths/6».eq_def, read_target, Lynx.Except.ok_bind]
    change ((Dispatcher.ofTable Erlang.program.fun_table (depth + 2)).pure editObservedTarget
      #[_, encodeTarget (_, _), _, _, _] >>= _) = _
    rw [update_reads_then_edits, edited, Lynx.Except.ok_bind]
    rfl

private theorem read_array_slot (items : List Term) (index : Int)
    (normalized : «index/1» (.integer index) = .ok (.integer index)) :
    «get/2» (arrayTerm (.list items)) (singletonPath index) =
      .ok (okTerm (arrayElement items (arraySlot index items.length))) := by
  have read := read_array_index (ArrayAt.tagged items) (show «numeric_key?/1» (.integer index) = .ok Term.true from rfl)
    normalized
  unfold «get/2»
  change «walk/2» (arrayTerm (.list items)) (singletonPath index) = _
  rw [«walk/2».eq_def]
  change («access/2» (arrayTerm (.list items)) (.integer index) >>= _) = _
  rw [read, Lynx.Except.ok_bind]
  change «walk/2» _ .nil = _
  rw [«walk/2».eq_def]
  rfl

theorem observed_update_batch_law (first second third value unread : Term) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «update_assignment_defers_deletion_and_reads_the_changed_root:ensures/5»
        Erlang.program.fun_table depth first second third value unread = .ok Term.true := by
  let original := [first, second, third]
  let final := [first, value, third]
  let encode (items : List Term) := arrayTerm (.list items)
  let targets := [(singletonPath 0, UpdateOutput.empty), (singletonPath 1, .value value), (singletonPath (-2), .current)]
  let deferred := Term.list [singletonPath 0]
  have emptyStep (source : Term) : applyObserved (encode original) (singletonPath 0) .nil source .empty =
      .ok (continued (encode original) deferred source) := by
    unfold applyObserved
    rw [read_array_slot original 0 rfl]
    rfl
  have writeStep (source : Term) : applyObserved (encode original) (singletonPath 1) deferred source (.value value) =
      .ok (continued (encode final) deferred source) := by
    unfold applyObserved writeObserved
    rw [read_array_slot original 1 rfl]
    change («set/3» (encode original) (singletonPath 1) value >>= _) = _
    rw [set_array_slot original 1 value rfl (by simp [arraySlot]) (by simp [arraySlot])]
    rfl
  have aliasStep (source : Term) : applyObserved (encode final) (singletonPath (-2)) deferred source .current =
      .ok (continued (encode final) deferred source) := by
    unfold applyObserved writeObserved
    rw [read_array_slot final (-2) rfl]
    change («set/3» (encode final) (singletonPath (-2)) value >>= _) = _
    rw [set_array_slot final (-2) value rfl (by simp [final, arraySlot]) (by simp [final, arraySlot])]
    rfl
  have batch : ObservedBatch unread (encode original) .nil targets (finishedBatch (encode final) deferred unread) :=
    .next (emptyStep _) (.next (writeStep _) (.next (aliasStep _) (.halt _ _)))
  refine ⟨2, fun depth enough => ?_⟩
  obtain ⟨depth, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  unfold Lynx.apply «update_assignment_defers_deletion_and_reads_the_changed_root:ensures/5»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («apply_paths/6» (Dispatcher.ofTable Erlang.program.fun_table (depth + 2))
    (batchScan (targets.map encodeTarget) unread) (encode original) updateMode .nil readBatchTarget editObservedTarget >>= _) = _
  rw [observed_batch_follows_updates depth batch [], Lynx.Except.ok_bind]
  simp [finishedBatch, batchSource, encode, final, arrayTerm, deferred, singletonPath, «=:=/2»]

end Elixir.BeamJQ.PathLawsTest
