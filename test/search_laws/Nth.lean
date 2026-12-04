module

public import Last

@[expose] public section

namespace Elixir.BeamJQ.SearchLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Evaluator.Search

def continueAt (index : Term) : Term := .tuple #[.atom "continue", index]

theorem nth_skips_one (dispatch : Dispatcher) (advance step scan index value next remaining : Term)
    (observed : dispatch.pure advance #[scan] = .ok (withState (valueOutput value) next))
    (decremented : dispatch.pure step #[index] = .ok (continueAt remaining)) :
    «nth/4» dispatch advance scan index step = «nth/4» dispatch advance next remaining step := by
  unfold «nth/4»
  rw [observed, Lynx.Except.ok_bind]
  conv => lhs; unfold «nth_result/4»
  simp only [withState, valueOutput, Term.list, decremented, continueAt, Lynx.Except.ok_bind]

theorem nth_accepts_value (dispatch : Dispatcher) (advance step scan index value next : Term)
    (observed : dispatch.pure advance #[scan] = .ok (withState (valueOutput value) next))
    (ready : dispatch.pure step #[index] = .ok (.atom "select")) :
    «nth/4» dispatch advance scan index step = .ok (withState (valueOutput value) next) := by
  unfold «nth/4»
  rw [observed, Lynx.Except.ok_bind]
  conv => lhs; unfold «nth_result/4»
  simp only [withState, valueOutput, Term.list, ready, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok]

theorem nth_stops_at_exhaustion (dispatch : Dispatcher) (advance step scan index final : Term)
    (observed : dispatch.pure advance #[scan] = .ok (halted final)) :
    «nth/4» dispatch advance scan index step = .ok (halted final) := by
  unfold «nth/4»
  rw [observed, Lynx.Except.ok_bind]
  unfold «nth_result/4»
  rfl

theorem nth_stops_at_generator_error (dispatch : Dispatcher) (advance step scan index error failed : Term)
    (observed : dispatch.pure advance #[scan] = .ok (withState (errorOutput error) failed)) :
    «nth/4» dispatch advance scan index step = .ok (withState (errorOutput error) failed) := by
  unfold «nth/4»
  rw [observed, Lynx.Except.ok_bind]
  unfold «nth_result/4»
  rfl

theorem nth_returns_counter_error (dispatch : Dispatcher) (advance step scan index value next error : Term)
    (observed : dispatch.pure advance #[scan] = .ok (withState (valueOutput value) next))
    (failed : dispatch.pure step #[index] = .ok (.tuple #[.atom "error", error])) :
    «nth/4» dispatch advance scan index step = .ok (withState (errorOutput error) next) := by
  unfold «nth/4»
  rw [observed, Lynx.Except.ok_bind]
  conv => lhs; unfold «nth_result/4»
  simp only [withState, valueOutput, errorOutput, Term.list, failed, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok]

-- Every skip consumes one value and one counter transition. The remaining
-- generator can supply a value, an error, or exhaustion at that point.
inductive NthSkipped (dispatch : Dispatcher) (advance step : Term) : Nat → Term → Term → Term → Term → Prop
  | zero {scan index : Term} : NthSkipped dispatch advance step 0 scan index scan index
  | next {count : Nat} {scan index value following remaining final finalIndex : Term}
      (observed : dispatch.pure advance #[scan] = .ok (withState (valueOutput value) following))
      (decremented : dispatch.pure step #[index] = .ok (continueAt remaining))
      (skips : NthSkipped dispatch advance step count following remaining final finalIndex) :
      NthSkipped dispatch advance step (count + 1) scan index final finalIndex

theorem nth_after_skips (dispatch : Dispatcher) (advance step scan index final finalIndex : Term)
    (count : Nat) (trace : NthSkipped dispatch advance step count scan index final finalIndex) :
    «nth/4» dispatch advance scan index step = «nth/4» dispatch advance final finalIndex step := by
  induction trace with
  | zero => rfl
  | next observed decremented _ ih =>
    rw [nth_skips_one dispatch advance step _ _ _ _ _ observed decremented, ih]

def nextEvent : Term :=
  .function false "Elixir.BeamJQ.SearchLawsTest" "next_event" 1 #[]

def stepCount : Term :=
  .function false "Elixir.BeamJQ.SearchLawsTest" "step_count" 1 #[]

def valueEvent (value : Term) : Term := .tuple #[.atom "value", value]

def testDispatch (depth : Nat) : Dispatcher :=
  Dispatcher.ofTable Erlang.program.fun_table depth

private theorem test_reads_value (depth : Nat) (value unread : Term) :
    (testDispatch depth).pure nextEvent #[.cons (valueEvent value) unread] =
      .ok (withState (valueOutput value) unread) := by
  unfold testDispatch nextEvent
  rw [Erlang.program.«Elixir.BeamJQ.SearchLawsTest:next_event/1».pure]
  rfl

private theorem test_reads_end (depth : Nat) :
    (testDispatch depth).pure nextEvent #[.nil] = .ok (halted .nil) := by
  unfold testDispatch nextEvent
  rw [Erlang.program.«Elixir.BeamJQ.SearchLawsTest:next_event/1».pure]
  rfl

private theorem test_selects (depth : Nat) :
    (testDispatch depth).pure stepCount #[.integer 0] = .ok (.atom "select") := by
  unfold testDispatch stepCount
  rw [Erlang.program.«Elixir.BeamJQ.SearchLawsTest:step_count/1».pure]
  rfl

private theorem test_counts_down (depth index : Nat) :
    (testDispatch depth).pure stepCount #[.integer (index + 1 : Nat)] =
      .ok (continueAt (.integer index)) := by
  unfold testDispatch stepCount
  rw [Erlang.program.«Elixir.BeamJQ.SearchLawsTest:step_count/1».pure]
  have nonzero : (↑(index + 1) : Int) ≠ 0 := by omega
  unfold «step_count/1»
  split
  · rename_i equality
    exact (nonzero (Term.integer.inj equality)).elim
  · simp [continueAt]

def valueTrace (values : List Term) : Term := Term.list (values.map valueEvent)

def nthObservation (values : List Term) (index : Nat) : Term :=
  match values.drop index with
  | [] => halted .nil
  | value :: unread => withState (valueOutput value) (valueTrace unread)

theorem nth_agrees_with_zero_based_index (depth : Nat) (values : List Term) (index : Nat) :
    «nth/4» (testDispatch depth) nextEvent (valueTrace values) (.integer index) stepCount =
      .ok (nthObservation values index) := by
  induction values generalizing index with
  | nil =>
    simpa only [nthObservation, valueTrace, List.drop_nil, List.map_nil, Term.list] using
      nth_stops_at_exhaustion (testDispatch depth) nextEvent stepCount .nil (.integer index) .nil (test_reads_end depth)
  | cons value unread ih =>
    cases index with
    | zero => exact nth_accepts_value _ _ _ _ _ _ _ (test_reads_value depth value _) (test_selects depth)
    | succ index =>
      change «nth/4» (testDispatch depth) nextEvent (.cons (valueEvent value) (valueTrace unread))
        (.integer (index + 1 : Nat)) stepCount = .ok (nthObservation unread index)
      rw [nth_skips_one _ _ _ _ _ _ _ _ (test_reads_value depth value _) (test_counts_down depth index)]
      exact ih index

theorem nth_two_law (depth : Nat) (first second selected rest : Term) :
    Lynx.apply «nth_selects_after_two_values:ensures/4» Erlang.program.fun_table depth first second selected rest =
      .ok Term.true := by
  let afterFirst := Term.cons (valueEvent second) (.cons (valueEvent selected) rest)
  let afterSecond := Term.cons (valueEvent selected) rest
  have skips : NthSkipped (testDispatch depth) nextEvent stepCount 2
      (.cons (valueEvent first) afterFirst) (.integer 2) afterSecond (.integer 0) :=
    .next (test_reads_value depth first afterFirst) (test_counts_down depth 1)
      (.next (test_reads_value depth second afterSecond) (test_counts_down depth 0) .zero)
  have result := (nth_after_skips _ _ _ _ _ _ _ _ skips).trans
    (nth_accepts_value _ _ _ _ _ _ _ (test_reads_value depth selected rest) (test_selects depth))
  unfold Lynx.apply «nth_selects_after_two_values:ensures/4»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («nth/4» (testDispatch depth) nextEvent (.cons (valueEvent first) afterFirst) (.integer 2) stepCount >>= _) = _
  rw [result, Lynx.Except.ok_bind]
  simp [withState, valueOutput, Erlang.erlang.«=:=/2»]

theorem nth_generator_error_law (depth : Nat) (error rest index : Term) :
    Lynx.apply «nth_preserves_generator_error:ensures/3» Erlang.program.fun_table depth error rest index =
      .ok Term.true := by
  let scan := Term.cons (.tuple #[.atom "error", error]) rest
  have observed : (testDispatch depth).pure nextEvent #[scan] = .ok (withState (errorOutput error) rest) := by
    unfold testDispatch nextEvent
    rw [Erlang.program.«Elixir.BeamJQ.SearchLawsTest:next_event/1».pure]
    rfl
  have result := nth_stops_at_generator_error (testDispatch depth) nextEvent stepCount scan index error rest observed
  unfold Lynx.apply «nth_preserves_generator_error:ensures/3»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («nth/4» (testDispatch depth) nextEvent scan index stepCount >>= _) = _
  rw [result, Lynx.Except.ok_bind]
  simp [withState, errorOutput, Erlang.erlang.«=:=/2»]

end Elixir.BeamJQ.SearchLawsTest
