module

public import Elixir.BeamJQ.OrderRunsLawsTest
public import RunModel
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.OrderRunsLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Evaluator.OrderRuns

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
