module

public import Elixir.BeamJQ.FoldLawsTest
public import Elixir.BeamJQ.Evaluator.Fold

@[expose] public section

namespace Elixir.BeamJQ.FoldLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Fold
open Erlang.erlang
open Erlang.lists

def job (key : Term) (fields : List Term) : Term := .tuple ⟨key :: fields⟩

def prependJobs (jobs : List (Term × List Term)) (pending : Term) : Term :=
  jobs.foldr (fun (key, fields) tail => .cons (job key fields) tail) pending

def independent (id : Term) (jobs : List (Term × List Term)) : Prop :=
  ∀ job ∈ jobs, Term.equal (Term.fuel job.1 id) job.1 id = false

private theorem keyfind_preserves_frame (id payload pending : Term) (earlier : List (Term × List Term))
    (other : independent id earlier) :
    «keyfind/3» id (.integer 1) (prependJobs earlier (.cons (job id [payload]) pending)) =
      .ok (job id [payload]) := by
  induction earlier with
  | nil =>
    simp [prependJobs, «keyfind/3», job]
  | cons frame rest ih =>
    cases frame with
    | mk key fields =>
      have different : Term.equal (Term.fuel key id) key id = false := other (key, fields) List.mem_cons_self
      have remaining := ih (fun entry member => other entry (List.mem_cons_of_mem _ member))
      simp at different
      simp [prependJobs, job] at remaining
      simp [prependJobs, «keyfind/3», job, different, remaining]

private theorem keyfind_in_pending (id payload pending : Term) (earlier : List (Term × List Term))
    (other : independent id earlier) :
    Elixir.List.«keyfind/3» (prependJobs earlier (.cons (job id [payload]) pending)) id (.integer 0) =
      .ok (job id [payload]) := by
  simp only [Elixir.List.«keyfind/3», Elixir.List.«keyfind/4», «+/2_integers», Int.zero_add, Lynx.Except.ok_bind]
  rw [keyfind_preserves_frame _ _ _ _ other, Lynx.Except.ok_bind]
  simp [job, Term.isMember]

private theorem keyreplace_first (id old new pending : Term) (earlier : List (Term × List Term))
    (other : independent id earlier) :
    «keyreplace3/4» id (.integer 1) (prependJobs earlier (.cons (job id [old]) pending)) (job id [new]) =
      .ok (prependJobs earlier (.cons (job id [new]) pending)) := by
  induction earlier with
  | nil =>
    simp [prependJobs, «keyreplace3/4», job, «element/2», «==/2», Term.true]
  | cons frame rest ih =>
    cases frame with
    | mk key fields =>
      have different : Term.equal (Term.fuel key id) key id = false := other (key, fields) List.mem_cons_self
      have remaining := ih (fun entry member => other entry (List.mem_cons_of_mem _ member))
      simp at different
      simp [prependJobs, job] at remaining
      conv => lhs; unfold «keyreplace3/4» prependJobs
      simp [job, «element/2», «==/2», different, remaining, prependJobs, Term.false]

private theorem replaces_pending_frame (id old new pending : Term) (earlier : List (Term × List Term))
    (other : independent id earlier) :
    Elixir.List.«keyreplace/4» (prependJobs earlier (.cons (job id [old]) pending)) id (.integer 0) (job id [new]) =
      .ok (prependJobs earlier (.cons (job id [new]) pending)) := by
  unfold Elixir.List.«keyreplace/4» «keyreplace/4»
  simp [job, «+/2_integers», «>/2_integers», «and/2», Term.true]
  exact keyreplace_first _ _ _ _ _ other

def inputFrame (value : Term) : Term := .tuple #[.atom "reduce_input", value]

def accumulatorFrame (mode pipeline context value : Term) : Term :=
  .tuple #[.atom "fold_finish", value, mode, pipeline, context]

def foldPending (id mode pipeline context value pending : Term) (earlier : List (Term × List Term)) : Term :=
  prependJobs earlier (.cons (job id [accumulatorFrame mode pipeline context value]) pending)

theorem fold_input_taken (id current pending : Term) (earlier : List (Term × List Term))
    (other : independent id earlier) :
    «take_input/2» (prependJobs earlier (.cons (job id [inputFrame current]) pending)) id =
      .ok (.tuple #[current, prependJobs earlier (.cons (job id [inputFrame (.atom "nil")]) pending)]) := by
  unfold «take_input/2»
  rw [keyfind_in_pending _ _ _ _ other, Lynx.Except.ok_bind]
  have replace := replaces_pending_frame id (inputFrame current) (inputFrame (.atom "nil")) pending earlier other
  simp [inputFrame, job, «=:=/2», Term.true] at replace ⊢
  rw [replace]
  rfl

theorem fold_replaces_accumulator (id mode pipeline context previous value pending : Term)
    (earlier : List (Term × List Term)) (other : independent id earlier) :
    «replace_accumulator/3» (foldPending id mode pipeline context previous pending earlier) id value =
      .ok (.tuple #[previous, foldPending id mode pipeline context value pending earlier]) := by
  unfold «replace_accumulator/3» foldPending
  rw [keyfind_in_pending _ _ _ _ other, Lynx.Except.ok_bind]
  have replace := replaces_pending_frame id (accumulatorFrame mode pipeline context previous)
    (accumulatorFrame mode pipeline context value) pending earlier other
  simp [accumulatorFrame, job, «=:=/2», Term.true] at replace ⊢
  rw [replace]
  rfl

theorem fold_moves_accumulator_into_update (id mode pipeline context previous pending : Term)
    (earlier : List (Term × List Term)) (other : independent id earlier) :
    «take_accumulator/2» (foldPending id mode pipeline context previous pending earlier) id =
      .ok (.tuple #[previous, foldPending id mode pipeline context (.atom "nil") pending earlier]) :=
  fold_replaces_accumulator _ _ _ _ _ _ _ _ other

inductive FoldMode where
  | reduce
  | foreach (extract : Term)

def FoldMode.encode : FoldMode → Term
  | .reduce => .atom "reduce"
  | .foreach extract => .tuple #[.atom "foreach", extract]

def FoldMode.onUpdate (mode : FoldMode) (value pending : Term) : Term :=
  match mode with
  | .reduce => .tuple #[.atom "advance", pending]
  | .foreach extract => .tuple #[.atom "extract", extract, value, pending]

theorem fold_update_action (mode : FoldMode) (id pipeline context previous value pending : Term)
    (earlier : List (Term × List Term)) (other : independent id earlier) :
    «accept_update/4» (foldPending id mode.encode pipeline context previous pending earlier) id value mode.encode =
      .ok (mode.onUpdate value (foldPending id mode.encode pipeline context value pending earlier)) := by
  unfold «accept_update/4»
  rw [fold_replaces_accumulator _ _ _ _ _ _ _ _ other, Lynx.Except.ok_bind]
  cases mode <;> rfl

def replayUpdates (mode : FoldMode) (id : Term) : List Term → Term → Except Lynx.Exception (List Term × Term)
  | [], pending => .ok ([], pending)
  | value :: rest, pending => do
    match ← «accept_update/4» pending id value mode.encode with
    | .tuple ⟨[.atom "advance", saved]⟩ => replayUpdates mode id rest saved
    | .tuple ⟨[.atom "extract", _, current, saved]⟩ => do
      let (later, final) ← replayUpdates mode id rest saved
      pure (current :: later, final)
    | other => .error (.error other)

def extractInputs (mode : FoldMode) (updates : List Term) : List Term :=
  match mode with | .reduce => [] | .foreach _ => updates

theorem fold_keeps_last_update_and_ordered_extracts (mode : FoldMode) (id pipeline context initial pending : Term)
    (earlier : List (Term × List Term)) (other : independent id earlier) (updates : List Term) :
    replayUpdates mode id updates (foldPending id mode.encode pipeline context initial pending earlier) =
      .ok (extractInputs mode updates, foldPending id mode.encode pipeline context
        (updates.getLast?.getD initial) pending earlier) := by
  induction updates generalizing initial with
  | nil => cases mode <;> rfl
  | cons value rest ih =>
    have last : ((value :: rest).getLast?).getD initial = rest.getLast?.getD value := by
      cases rest <;> simp [List.getLast?_cons]
    unfold replayUpdates
    rw [fold_update_action _ _ _ _ _ _ _ _ other, Lynx.Except.ok_bind, last]
    cases mode
    · exact ih value
    · change (do
        let (later, final) ← replayUpdates _ id rest
          (foldPending id _ pipeline context value pending earlier)
        pure (value :: later, final)) = _
      rw [ih]
      rfl

theorem takes_input_once_law (id current later : Term) :
    «takes_input_once:ensures/3» id current later = .ok Term.true := by
  have taken := fold_input_taken id current later [] (by simp [independent])
  unfold «takes_input_once:ensures/3»
  change («take_input/2» (prependJobs [] (.cons (job id [inputFrame current]) later)) id >>= _) = _
  rw [taken, Lynx.Except.ok_bind]
  simp [prependJobs, job, inputFrame, «=:=/2»]

theorem takes_accumulator_law (id value mode pipeline context later : Term) :
    «an_empty_update_leaves_null:ensures/6» id value mode pipeline context later = .ok Term.true := by
  have taken := fold_moves_accumulator_into_update id mode pipeline context value later [] (by simp [independent])
  unfold «an_empty_update_leaves_null:ensures/6»
  change («take_accumulator/2» (foldPending id mode pipeline context value later []) id >>= _) = _
  rw [taken, Lynx.Except.ok_bind]
  simp [foldPending, prependJobs, job, accumulatorFrame, «=:=/2»]

theorem foreach_extracts_committed_update_law (id before value filter pipeline context later : Term) :
    «foreach_extracts_the_committed_update:ensures/7» id before value filter pipeline context later =
      .ok Term.true := by
  let mode := FoldMode.foreach filter
  have action := fold_update_action mode id pipeline context before value later [] (by simp [independent])
  unfold «foreach_extracts_the_committed_update:ensures/7»
  change («accept_update/4» (foldPending id mode.encode pipeline context before later []) id value mode.encode >>= _) = _
  rw [action, Lynx.Except.ok_bind]
  simp [mode, FoldMode.encode, FoldMode.onUpdate, foldPending, prependJobs, job, accumulatorFrame, «=:=/2»]

end Elixir.BeamJQ.FoldLawsTest
