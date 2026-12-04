module

public import Elixir.BeamJQ.OrderRunsLawsTest
public import Elixir.BeamJQ.Evaluator.OrderRuns
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.OrderRunsLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Evaluator.OrderRuns

def entriesTerm (pairs : List (Term × Term)) : Term :=
  Term.list (pairs.map fun (key, value) => .tuple #[key, value])

def stored (group : Bool) (values : List Term) : Term :=
  if group then Term.list values else .atom "nil"

def stopped (d : Dispatcher) (equal key : Term) : List (Term × Term) → Prop
  | [] => True
  | first :: _ => d.pure equal #[key, first.1] = .ok Term.false

theorem scans_maximal_run (d : Dispatcher) (equal key : Term) (inside outside : List (Term × Term))
    (same : ∀ entry ∈ inside, d.pure equal #[key, entry.1] = .ok Term.true)
    (done : stopped d equal key outside) (group : Bool) (values : List Term) :
    «run_tail/4» d (entriesTerm (inside ++ outside)) key equal (stored group values) =
      .ok (.tuple #[stored group ((inside.map Prod.snd).reverse ++ values), entriesTerm outside]) := by
  induction inside generalizing values with
  | nil =>
    cases outside with
    | nil =>
      unfold «run_tail/4»
      rfl
    | cons entry rest =>
      obtain ⟨following, value⟩ := entry
      have boundary : d.pure equal #[key, following] = .ok Term.false := done
      unfold «run_tail/4»
      simp [entriesTerm, Term.list, boundary, Term.isMember, Term.false]
  | cons entry rest ih =>
    obtain ⟨following, value⟩ := entry
    have matched := same (following, value) List.mem_cons_self
    have later := ih (fun entry member => same entry (List.mem_cons_of_mem _ member)) (value :: values)
    conv => lhs; unfold «run_tail/4»
    cases group <;> cases values <;>
      simpa [entriesTerm, stored, Term.list, matched, Term.isMember, Term.true, Term.false,
        Erlang.erlang.«==/2», List.reverse_cons, List.append_assoc] using later

private theorem reverse_to (items tail : List Term) :
    Erlang.lists.«reverse/2» (Term.list items) (Term.list tail) =
      .ok (Term.list (items.reverse ++ tail)) := by
  induction items generalizing tail with
  | nil => rfl
  | cons first rest ih =>
    simpa [Term.list, Erlang.lists.«reverse/2», List.reverse_cons, List.append_assoc] using ih (first :: tail)

inductive Runs (d : Dispatcher) (equal : Term) : List (Term × Term) → List (List Term) → Prop
  | empty : Runs d equal [] []
  | run {key first : Term} {inside outside : List (Term × Term)} {later : List (List Term)}
      (same : ∀ entry ∈ inside, d.pure equal #[key, entry.1] = .ok Term.true)
      (done : stopped d equal key outside)
      (remaining : Runs d equal outside later) :
      Runs d equal ((key, first) :: inside ++ outside) ((first :: inside.map Prod.snd) :: later)

def runValue (group : Bool) (values : List Term) : Term :=
  if group then .tuple #[.atom "array", Term.list values] else values.headD (.atom "nil")

def runMode (group : Bool) : Term := if group then .atom "group" else .atom "unique"

theorem collects_runs_in_order (d : Dispatcher) (equal : Term) (pairs : List (Term × Term))
    (groups : List (List Term)) (runs : Runs d equal pairs groups) (group : Bool) (output : List Term) :
    «collect/4» d (runMode group) (entriesTerm pairs) equal (Term.list output) =
      .ok (Term.list (output.reverse ++ groups.map (runValue group))) := by
  induction runs generalizing output with
  | empty =>
    unfold «collect/4»
    exact reverse_to output []
  | @run key first inside outside later same done _ ih =>
    have scanned := scans_maximal_run d equal key inside outside same done group [first]
    conv => lhs; unfold «collect/4»
    cases group
    · change («run_tail/4» d (entriesTerm (inside ++ outside)) key equal (stored false [first]) >>= _) = _
      rw [scanned, Lynx.Except.ok_bind]
      simpa [runMode, stored, Term.list, runValue, List.reverse_cons, List.append_assoc] using ih (first :: output)
    · change («run_tail/4» d (entriesTerm (inside ++ outside)) key equal (stored true [first]) >>= _) = _
      rw [scanned, Lynx.Except.ok_bind]
      have reversed := reverse_to ((inside.map Prod.snd).reverse ++ [first]) []
      simp only [stored, ite_true] at *
      change (Erlang.lists.«reverse/2» (Term.list ((inside.map Prod.snd).reverse ++ [first])) .nil >>= _) = _
      rw [reversed, Lynx.Except.ok_bind]
      simpa [runMode, Term.list, runValue, List.reverse_cons, List.reverse_append, List.append_assoc] using
        ih (runValue true (first :: inside.map Prod.snd) :: output)

private def equalFn : Term := .function false "Elixir.BeamJQ.OrderRunsLawsTest" "equal" 2 #[]

theorem group_and_unique_law (depth : Nat) (first second third : Term) :
    Lynx.apply «group_and_unique_keep_stable_order:ensures/3» Erlang.program.fun_table depth first second third =
      .ok Term.true := by
  let d := Dispatcher.ofTable Erlang.program.fun_table depth
  let a := Term.atom "a"
  let b := Term.atom "b"
  have equal : d.pure equalFn #[a, a] = .ok Term.true := by
    unfold d equalFn
    rw [Erlang.program.«Elixir.BeamJQ.OrderRunsLawsTest:equal/2».pure]
    rfl
  have different : d.pure equalFn #[a,b] = .ok Term.false := by
    unfold d equalFn
    rw [Erlang.program.«Elixir.BeamJQ.OrderRunsLawsTest:equal/2».pure]
    rfl
  have runs : Runs d equalFn [(a, first), (a, second), (b, third)] [[first, second], [third]] := by
    refine .run (inside := [(a, second)]) (outside := [(b, third)]) ?_ different ?_
    · intro entry member
      have same : entry = (a, second) := by simpa using member
      rw [same]
      exact equal
    · exact .run (inside := []) (by simp) trivial .empty
  have grouped := collects_runs_in_order _ _ _ _ runs true []
  have unique := collects_runs_in_order _ _ _ _ runs false []
  unfold Lynx.apply «group_and_unique_keep_stable_order:ensures/3» «collect/3»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  have groupResult : «collect/4» d (.atom "group") (entriesTerm [(a, first), (a, second), (b, third)]) equalFn .nil =
      .ok (Term.list [runValue true [first,second], runValue true [third]]) := grouped
  have uniqueResult : «collect/4» d (.atom "unique") (entriesTerm [(a, first), (a, second), (b, third)]) equalFn .nil =
      .ok (Term.list [first,third]) := unique
  change ((«collect/4» d (.atom "group") (entriesTerm [(a, first), (a, second), (b, third)]) equalFn .nil) >>= _) = _
  rw [groupResult, Lynx.Except.ok_bind]
  have groupedSame : Erlang.erlang.«=:=/2» (Term.list [runValue true [first, second], runValue true [third]])
      (Term.list [runValue true [first, second], runValue true [third]]) = .ok Term.true := by
    simp [Erlang.erlang.«=:=/2»]
  change Lynx.Except.andAlso (Erlang.erlang.«=:=/2» _ (Term.list [runValue true [first, second], runValue true [third]]))
    («collect/4» d (.atom "unique") (entriesTerm [(a, first), (a, second), (b, third)]) equalFn .nil >>= _) = _
  rw [groupedSame, uniqueResult, Lynx.Except.ok_bind]
  simp [Lynx.Except.andAlso, Erlang.erlang.«=:=/2», Term.true]

end Elixir.BeamJQ.OrderRunsLawsTest
