module

public import Elixir.BeamJQ.SearchLawsTest
public import Elixir.BeamJQ.Evaluator.Search
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.SearchLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Evaluator.Search

def hasPath (path : Term) (fields : List (Term × Term)) : Term :=
  .map ((.atom "path", path) :: fields)

def valueOutput (value : Term) : Term := Term.list [.tuple #[.atom "value", value]]
def errorOutput (error : Term) : Term := Term.list [.tuple #[.atom "error", error]]
def withState (output state : Term) : Term := .tuple #[output, state]
def halted (state : Term) : Term := withState (.atom "halt") state

private theorem last_value_step (dispatch : Dispatcher) (advance value found caller : Term)
    (fields : List (Term × Term)) (previous : Term) :
    «last_result/4» dispatch advance (withState (valueOutput value) (hasPath found fields)) previous caller =
      (do
        let next ← dispatch.pure advance #[hasPath found fields]
        let path ← «last_path/2» caller found
        «last_result/4» dispatch advance next (withState (valueOutput value) path) caller) := by
  have foundPath : Term.getMapKeys [.atom "path"] (hasPath found fields) = [found] := rfl
  conv => lhs; unfold «last_result/4»
  simp only [withState, valueOutput, Term.list, foundPath]

private theorem last_halt_step (dispatch : Dispatcher) (advance output saved found caller : Term)
    (fields : List (Term × Term)) :
    «last_result/4» dispatch advance (halted (hasPath found fields)) (withState output saved) caller =
      .ok (withState output (hasPath saved ((.atom "path", found) :: fields))) := by
  unfold «last_result/4»
  rfl

private theorem last_error_step (dispatch : Dispatcher) (advance error next previous caller : Term) :
    «last_result/4» dispatch advance (withState (errorOutput error) next) previous caller =
      .ok (withState (errorOutput error) next) := by
  unfold «last_result/4»
  rfl

theorem last_restores_inactive_path (found : Term) :
    «last_path/2» .nil found = .ok .nil := rfl

theorem last_keeps_replacement_at_caller_path (keys value mode : Term) :
    «last_path/2» (.tuple #[keys, value, mode]) (.tuple #[keys, .atom "replaced", mode]) =
      .ok (.tuple #[keys, .atom "replaced", mode]) := by
  simp [«last_path/2», Erlang.erlang.«=:=/2», Erlang.erlang.«and/2», Term.true]

theorem last_uses_caller_or_replacement (caller found : Term) :
    «last_path/2» caller found = .ok caller ∨ «last_path/2» caller found = .ok found := by
  unfold «last_path/2»
  split
  · simp only [Erlang.erlang.«=:=/2», Lynx.Except.ok_bind]
    split <;> split <;> simp [Erlang.erlang.«and/2», Term.true, Term.false]
  · exact Or.inl rfl

inductive LastValues (dispatch : Dispatcher) (advance caller : Term) :
    Term → List (Term × Term) → Term → List (Term × Term) → Prop
  | halt {state found : Term} {fields : List (Term × Term)}
      (observed : dispatch.pure advance #[state] = .ok (halted (hasPath found fields))) :
      LastValues dispatch advance caller state [] found fields
  | value {state value found saved final : Term} {nextFields finalFields values : List (Term × Term)}
      (observed : dispatch.pure advance #[state] =
        .ok (withState (valueOutput value) (hasPath found nextFields)))
      (selected : «last_path/2» caller found = .ok saved)
      (continues : LastValues dispatch advance caller (hasPath found nextFields) values final finalFields) :
      LastValues dispatch advance caller state ((value, saved) :: values) final finalFields

inductive LastFailure (dispatch : Dispatcher) (advance caller : Term) : Term → Term → Term → Prop
  | error {state error failed : Term}
      (observed : dispatch.pure advance #[state] = .ok (withState (errorOutput error) failed)) :
      LastFailure dispatch advance caller state error failed
  | value {state value found saved error failed : Term} {fields : List (Term × Term)}
      (observed : dispatch.pure advance #[state] =
        .ok (withState (valueOutput value) (hasPath found fields)))
      (selected : «last_path/2» caller found = .ok saved)
      (continues : LastFailure dispatch advance caller (hasPath found fields) error failed) :
      LastFailure dispatch advance caller state error failed

def lastObservation (previous : Term × Term) (values : List (Term × Term)) : Term × Term :=
  (values.getLast?.map fun (value, path) => (valueOutput value, path)).getD previous

private theorem lastObservation_cons (previous : Term × Term) (value path : Term) (rest : List (Term × Term)) :
    lastObservation previous ((value, path) :: rest) = lastObservation (valueOutput value, path) rest := by
  cases rest <;> simp [lastObservation, List.getLast?_cons]

theorem last_retains_final_value (dispatch : Dispatcher) (advance caller state : Term)
    (values : List (Term × Term)) (found : Term) (fields : List (Term × Term))
    (trace : LastValues dispatch advance caller state values found fields) (previous : Term × Term) :
    (dispatch.pure advance #[state] >>= fun event =>
      «last_result/4» dispatch advance event (withState previous.1 previous.2) caller) =
      let (output, saved) := lastObservation previous values
      .ok (withState output (hasPath saved ((.atom "path", found) :: fields))) := by
  induction trace generalizing previous with
  | halt observed =>
    rw [observed, Lynx.Except.ok_bind, last_halt_step]
    rfl
  | @value _ value _ saved _ _ _ _ observed selected _ ih =>
    rw [observed, Lynx.Except.ok_bind, last_value_step, lastObservation_cons]
    simp only [selected, Lynx.Except.ok_bind]
    exact ih (valueOutput value, saved)

theorem last_propagates_first_error (dispatch : Dispatcher) (advance caller state error failed : Term)
    (trace : LastFailure dispatch advance caller state error failed) (previous : Term) :
    (dispatch.pure advance #[state] >>= fun event => «last_result/4» dispatch advance event previous caller) =
      .ok (withState (errorOutput error) failed) := by
  induction trace generalizing previous with
  | error observed => rw [observed, Lynx.Except.ok_bind, last_error_step]
  | value observed selected _ ih =>
    rw [observed, Lynx.Except.ok_bind, last_value_step]
    simpa only [selected, Lynx.Except.ok_bind] using ih _

theorem last_empty_law (depth : Nat) (path : Term) :
    Lynx.apply «last_has_no_value_for_an_empty_generator:ensures/1» Erlang.program.fun_table depth path =
      .ok Term.true := by
  let dispatch := Dispatcher.ofTable Erlang.program.fun_table depth
  let advance := Term.function false "Elixir.BeamJQ.SearchLawsTest" "halt" 1 #[]
  let state := hasPath path []
  have halt : dispatch.pure advance #[state] = .ok (halted state) := by
    unfold dispatch advance
    rw [Erlang.program.«Elixir.BeamJQ.SearchLawsTest:halt/1».pure]
    rfl
  have result := last_retains_final_value dispatch advance path state [] path [] (.halt halt) (.atom "halt", path)
  unfold Lynx.apply «last_has_no_value_for_an_empty_generator:ensures/1» «last/3»
  change ((dispatch.pure advance #[state] >>= fun event =>
    «last_result/4» dispatch advance event (withState (.atom "halt") path) path) >>= _) = _
  rw [result, Lynx.Except.ok_bind]
  rfl

theorem last_propagates_failure_law (depth : Nat) (error : Term) :
    Lynx.apply «last_propagates_failure:ensures/1» Erlang.program.fun_table depth error = .ok Term.true := by
  let dispatch := Dispatcher.ofTable Erlang.program.fun_table depth
  let advance := Term.function false "Elixir.BeamJQ.SearchLawsTest" "fail" 1 #[]
  have failure : dispatch.pure advance #[error] = .ok (withState (errorOutput error) error) := by
    unfold dispatch advance
    rw [Erlang.program.«Elixir.BeamJQ.SearchLawsTest:fail/1».pure]
    rfl
  have result := last_propagates_first_error dispatch advance (.atom "nil") error error error
    (.error failure) (withState (.atom "halt") (.atom "nil"))
  unfold Lynx.apply «last_propagates_failure:ensures/1» «last/3»
  change ((dispatch.pure advance #[error] >>= fun event =>
    «last_result/4» dispatch advance event (withState (.atom "halt") (.atom "nil")) (.atom "nil")) >>= _) = _
  rw [result, Lynx.Except.ok_bind]
  simp [withState, errorOutput, Erlang.erlang.«=:=/2»]

end Elixir.BeamJQ.SearchLawsTest
