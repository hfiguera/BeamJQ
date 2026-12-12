module

public import Elixir.BeamJQ.ArrayCollectorLawsTest
public import Elixir.BeamJQ.Evaluator.ArrayCollector
public import Elixir.BeamJQ.Evaluator.Projection
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.ArrayCollectorLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Evaluator.ArrayCollector

def valueEvent (value : Term) : Term := .tuple #[.atom "value", value]

def eventReturn (event state : Term) : Term := .tuple #[Term.list [event], state]

def halted (state : Term) : Term := .tuple #[.atom "halt", state]

def collectionReturn (items : List Term) (state : Term) : Term :=
  .tuple #[valueEvent (.tuple #[.atom "array", Term.list items]), state]

-- The callback may implement any source. This relation describes only the
-- finite observations needed to collect one array or propagate an error.
inductive Collection (dispatch : Dispatcher) (advance : Term) : Term → List Term → Term → Prop
  | halt {state final : Term} (observed : dispatch.pure advance #[state] = .ok (halted final)) :
      Collection dispatch advance state [] final
  | value {state next final value : Term} {rest : List Term}
      (observed : dispatch.pure advance #[state] = .ok (eventReturn (valueEvent value) next))
      (continues : Collection dispatch advance next rest final) :
      Collection dispatch advance state (value :: rest) final

inductive CollectionFailure (dispatch : Dispatcher) (advance : Term) : Term → Term → Term → Prop
  | error {state error final : Term}
      (observed : dispatch.pure advance #[state] = .ok (eventReturn error final))
      (failed : ∀ value, error ≠ valueEvent value) :
      CollectionFailure dispatch advance state error final
  | value {state next error final value : Term}
      (observed : dispatch.pure advance #[state] = .ok (eventReturn (valueEvent value) next))
      (continues : CollectionFailure dispatch advance next error final) :
      CollectionFailure dispatch advance state error final

private theorem reverses_into (items tail : List Term) :
    Erlang.lists.«reverse/2» (Term.list items) (Term.list tail) =
      .ok (Term.list (items.reverse ++ tail)) := by
  induction items generalizing tail with
  | nil => rfl
  | cons head rest ih =>
    simpa [Term.list, Erlang.lists.«reverse/2», List.reverse_cons, List.append_assoc] using ih (head :: tail)

theorem collects_values (dispatch : Dispatcher) (advance state final : Term) (values reversed : List Term)
    (events : Collection dispatch advance state values final) :
    «collect/3» dispatch advance state (Term.list reversed) =
      .ok (collectionReturn (reversed.reverse ++ values) final) := by
  induction events generalizing reversed with
  | halt observed =>
    unfold «collect/3»
    rw [observed, Lynx.Except.ok_bind]
    change (Erlang.lists.«reverse/2» (Term.list reversed) (Term.list []) >>= _) = _
    rw [reverses_into reversed []]
    rfl
  | value observed _ ih =>
    unfold «collect/3»
    rw [observed, Lynx.Except.ok_bind]
    simp only [eventReturn, valueEvent, Term.list]
    simpa only [Term.list, List.reverse_cons, List.append_assoc, List.singleton_append] using ih (_ :: reversed)

theorem propagates_error (dispatch : Dispatcher) (advance state error final : Term) (reversed : List Term)
    (events : CollectionFailure dispatch advance state error final) :
    «collect/3» dispatch advance state (Term.list reversed) = .ok (.tuple #[error, final]) := by
  induction events generalizing reversed with
  | error observed failed =>
    unfold «collect/3»
    rw [observed, Lynx.Except.ok_bind]
    simp only [eventReturn, Term.list]
    split
    · rename_i equation
      simp at equation
    · rename_i value _ equation
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.cons.injEq, and_true] at equation
      exact (failed value equation.1).elim
    · rename_i equation
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.cons.injEq, and_true] at equation
      rcases equation with ⟨rfl, rfl⟩
      rfl
    · rename_i rejected
      exact (rejected _ _ rfl).elim
  | value observed _ ih =>
    unfold «collect/3»
    rw [observed, Lynx.Except.ok_bind]
    simp only [eventReturn, valueEvent, Term.list]
    exact ih (_ :: reversed)

private theorem proper_list_decodes (input : Term) (proper : «proper_list?/1» input = .ok Term.true) :
    ∃ values : List Term, input = Term.list values := by
  cases input <;> simp [«proper_list?/1», Term.true] at proper
  · exact ⟨[], rfl⟩
  · rename_i first rest
    obtain ⟨values, rfl⟩ := proper_list_decodes rest proper
    exact ⟨first :: values, rfl⟩

private def advanceList : Term :=
  .function false "Elixir.BeamJQ.ArrayCollectorLawsTest" "advance_list" 1 #[]

private def advanceEvents : Term :=
  .function false "Elixir.BeamJQ.ArrayCollectorLawsTest" "advance_events" 1 #[]

private theorem list_events (depth : Nat) (values : List Term) :
    Collection (Dispatcher.ofTable Erlang.program.fun_table depth) advanceList (Term.list values) values .nil := by
  induction values with
  | nil =>
    apply Collection.halt
    unfold advanceList
    rw [Erlang.program.«Elixir.BeamJQ.ArrayCollectorLawsTest:advance_list/1».pure]
    rfl
  | cons first rest ih =>
    refine Collection.value ?_ ih
    unfold advanceList
    rw [Erlang.program.«Elixir.BeamJQ.ArrayCollectorLawsTest:advance_list/1».pure]
    rfl

theorem collects_list_law (depth : Nat) (items : Term)
    (required : «collects_list:requires/1» items = .ok Term.true) :
    Lynx.apply «collects_list:ensures/1» Erlang.program.fun_table depth items = .ok Term.true := by
  obtain ⟨values, rfl⟩ := proper_list_decodes items required
  have collected := collects_values _ advanceList _ .nil values [] (list_events depth values)
  unfold Lynx.apply «collects_list:ensures/1» «collect/2»
  change («collect/3» (Dispatcher.ofTable Erlang.program.fun_table depth) advanceList (Term.list values)
    (Term.list []) >>= _) = _
  rw [collected, Lynx.Except.ok_bind]
  simp [collectionReturn, valueEvent, Erlang.erlang.«=:=/2»]

theorem discards_partial_array_law (depth : Nat) (first error rest : Term) :
    Lynx.apply «discards_partial_array:ensures/3» Erlang.program.fun_table depth first error rest = .ok Term.true := by
  let dispatch := Dispatcher.ofTable Erlang.program.fun_table depth
  let failure := Term.tuple #[.atom "error", error]
  let next := Term.cons failure rest
  let state := Term.cons (valueEvent first) next
  have sawValue : dispatch.pure advanceEvents #[state] = .ok (eventReturn (valueEvent first) next) := by
    unfold dispatch advanceEvents
    rw [Erlang.program.«Elixir.BeamJQ.ArrayCollectorLawsTest:advance_events/1».pure]
    rfl
  have sawError : dispatch.pure advanceEvents #[next] = .ok (eventReturn failure rest) := by
    unfold dispatch advanceEvents
    rw [Erlang.program.«Elixir.BeamJQ.ArrayCollectorLawsTest:advance_events/1».pure]
    rfl
  have different : ∀ value, failure ≠ valueEvent value := by
    intro value same
    simp [failure, valueEvent] at same
  have collected := propagates_error dispatch advanceEvents state failure rest []
    (.value sawValue (.error sawError different))
  unfold Lynx.apply «discards_partial_array:ensures/3» «collect/2»
  change («collect/3» dispatch advanceEvents state (Term.list []) >>= _) = _
  rw [collected, Lynx.Except.ok_bind]
  simp [Erlang.erlang.«=:=/2», failure]

private def success : Term :=
  .function false "Elixir.BeamJQ.ArrayCollectorLawsTest" "success" 1 #[]

def projected (values : List Term) : Term :=
  .tuple #[.atom "ok", .tuple #[.atom "array", .list values]]

inductive ProjectedSteps (dispatch : Dispatcher) (project : Term) : List Term → List Term → Prop
  | nil : ProjectedSteps dispatch project [] []
  | skip {item : Term} {items output : List Term}
      (step : dispatch.pure project #[item] = .ok (.atom "skip"))
      (rest : ProjectedSteps dispatch project items output) :
      ProjectedSteps dispatch project (item :: items) output
  | cons {item value : Term} {items output : List Term}
      (step : dispatch.pure project #[item] = .ok (.tuple #[.atom "ok", value]))
      (rest : ProjectedSteps dispatch project items output) :
      ProjectedSteps dispatch project (item :: items) (value :: output)

-- Skips leave the accumulated prefix intact. Retained results stay in input order.
theorem projects_in_order (dispatch : Dispatcher) (project : Term) (items output reversed : List Term)
    (steps : ProjectedSteps dispatch project items output) :
    Elixir.BeamJQ.Evaluator.Projection.«collect/3» dispatch (Term.list items) project (Term.list reversed) =
      .ok (projected (reversed.reverse ++ output)) := by
  induction steps generalizing reversed with
  | nil =>
    unfold Elixir.BeamJQ.Evaluator.Projection.«collect/3»
    change (Erlang.lists.«reverse/2» (Term.list reversed) (Term.list []) >>= _) = _
    rw [reverses_into reversed []]
    rfl
  | skip step _ ih =>
    unfold Elixir.BeamJQ.Evaluator.Projection.«collect/3»
    rw [step, Lynx.Except.ok_bind]
    exact ih reversed
  | @cons item value items output step _ ih =>
    unfold Elixir.BeamJQ.Evaluator.Projection.«collect/3»
    rw [step, Lynx.Except.ok_bind]
    simpa only [Term.list, List.reverse_cons, List.append_assoc, List.singleton_append] using ih (value :: reversed)

theorem projection_list_law (depth : Nat) (items : Term)
    (required : «projection_preserves_list:requires/1» items = .ok Term.true) :
    Lynx.apply «projection_preserves_list:ensures/1» Erlang.program.fun_table depth items = .ok Term.true := by
  obtain ⟨values, rfl⟩ := proper_list_decodes items required
  let dispatch := Dispatcher.ofTable Erlang.program.fun_table depth
  clear required
  have steps : ProjectedSteps dispatch success values values := by
    induction values with
    | nil => exact .nil
    | cons item rest ih =>
      refine .cons ?_ ih
      unfold dispatch success
      rw [Erlang.program.«Elixir.BeamJQ.ArrayCollectorLawsTest:success/1».pure]
      rfl
  have collected := projects_in_order dispatch success values values [] steps
  unfold Lynx.apply «projection_preserves_list:ensures/1»
  have start : Elixir.BeamJQ.Evaluator.Projection.«map/2» dispatch (Term.list values) success =
      Elixir.BeamJQ.Evaluator.Projection.«collect/3» dispatch (Term.list values) success (Term.list []) := by
    cases values <;> rfl
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change (Elixir.BeamJQ.Evaluator.Projection.«map/2» dispatch (Term.list values) success >>= _) = _
  rw [start, collected, Lynx.Except.ok_bind]
  simp [projected, Erlang.erlang.«=:=/2»]

theorem projection_skip_law (depth : Nat) (first last : Term) :
    Lynx.apply «projection_skips_unselected_items:ensures/2» Erlang.program.fun_table depth first last =
      .ok Term.true := by
  unfold Lynx.apply «projection_skips_unselected_items:ensures/2» Elixir.BeamJQ.Evaluator.Projection.«map/2»
  simp [Elixir.BeamJQ.Evaluator.Projection.«collect/3», «result/1», Erlang.lists.«reverse/2», Erlang.erlang.«=:=/2»]

theorem projection_error_law (depth : Nat) (first reason rest : Term) :
    Lynx.apply «projection_stops_at_error:ensures/3» Erlang.program.fun_table depth first reason rest =
      .ok Term.true := by
  unfold Lynx.apply «projection_stops_at_error:ensures/3» Elixir.BeamJQ.Evaluator.Projection.«map/2»
  simp [Elixir.BeamJQ.Evaluator.Projection.«collect/3», «result/1», Erlang.erlang.«=:=/2»]

end Elixir.BeamJQ.ArrayCollectorLawsTest
