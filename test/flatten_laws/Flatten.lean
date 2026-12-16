module

public import Elixir.BeamJQ.FlattenLawsTest
public import Traversal
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.FlattenLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Evaluator.FlattenWorklist

private def stopDispatch (depth : Nat) : Dispatcher :=
  Dispatcher.ofTable Erlang.program.fun_table depth

private def stopFunction : Term := .function false "Elixir.BeamJQ.FlattenLawsTest" "stop" 1 #[]

theorem unbounded_order_law (depth : Nat) (number : Term)
    (typed : «unbounded_visits_nested_values_in_order:requires/1» number = .ok Term.true) :
    Lynx.apply «unbounded_visits_nested_values_in_order:ensures/1» Erlang.program.fun_table depth number = .ok Term.true := by
  cases number <;> simp [«unbounded_visits_nested_values_in_order:requires/1», Erlang.erlang.«is_integer/1», Term.true, Term.false] at typed
  rename_i n
  let scalars : List Term := [.integer n, .atom "true"]
  let nested : List Term := [.nil, arrayTerm scalars]
  let items : List Term := [arrayTerm nested, .atom "nil"]
  let leaves := scalars ++ [.atom "nil"]
  let dispatcher := stopDispatch depth
  have walk : FlattenItems dispatcher stopFunction unbounded items leaves :=
    .branch (unbounded_opens_tagged_arrays _ _ _)
      (.branch (unbounded_opens_lists _ _ []) .empty
        (.branch (unbounded_opens_tagged_arrays _ _ _)
          (.leaf (by unfold «descend/3»; rfl) (.leaf (by unfold «descend/3»; rfl) .empty))
          .empty))
      (.leaf (by unfold «descend/3»; rfl) .empty)
  have result := flatten_visits_leaves_in_order _ _ _ _ _ walk
  unfold Lynx.apply «unbounded_visits_nested_values_in_order:ensures/1»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («run/3» dispatcher (Term.list items) unbounded stopFunction >>= _) = _
  rw [result, Lynx.Except.ok_bind]
  exact Erlang.erlang.«=:=/2_self» _

theorem depth_stop_law (depth : Nat) (value : Term) :
    Lynx.apply «depth_stop_keeps_the_nested_array:ensures/1» Erlang.program.fun_table depth value = .ok Term.true := by
  let dispatcher := stopDispatch depth
  let item := arrayTerm [value]
  have stopped : dispatcher.pure stopFunction #[.integer 0] = .ok (.atom "leaf") := by
    unfold dispatcher stopDispatch stopFunction
    rw [Erlang.program.«Elixir.BeamJQ.FlattenLawsTest:stop/1».pure]
    rfl
  have observed : «descend/3» dispatcher item (.integer 0) stopFunction = .ok (.atom "leaf") := by
    conv => lhs; unfold «descend/3»
    change «descend/3» dispatcher (Term.list [value]) (.integer 0) stopFunction = _
    unfold «descend/3»
    simp [Erlang.erlang.«is_list/1», Term.true, stopped]
  have result := flatten_visits_leaves_in_order dispatcher stopFunction (.integer 0)
    [item] [item] (.leaf observed .empty)
  unfold Lynx.apply «depth_stop_keeps_the_nested_array:ensures/1»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («run/3» dispatcher (Term.list [item]) (.integer 0) stopFunction >>= _) = _
  rw [result, Lynx.Except.ok_bind]
  simp [flattenResult, arrayTerm, item, Erlang.erlang.«=:=/2»]

theorem unbounded_forest_law (fuel : Nat) (number fields : Term)
    (required : «unbounded_preserves_leaf_payloads_in_mixed_arrays:requires/2» number fields =
      .ok Term.true) :
    Lynx.apply «unbounded_preserves_leaf_payloads_in_mixed_arrays:ensures/2»
      Erlang.program.fun_table fuel number fields = .ok Term.true := by
  change Erlang.erlang.«is_map/1» fields = .ok Term.true at required
  cases fields <;> simp [Erlang.erlang.«is_map/1», Term.true] at required
  rename_i fields
  let forest : Forest := .array true
    (.array false .empty (.leaf (.object fields) .empty))
    (.array false (.array false (.leaf (.number number) .empty) .empty) .empty)
  unfold Lynx.apply «unbounded_preserves_leaf_payloads_in_mixed_arrays:ensures/2»
  change («run/3» (stopDispatch fuel) (Term.list forest.encode) unbounded stopFunction >>= _) = _
  rw [unbounded_flattens_any_finite_forest, Lynx.Except.ok_bind]
  simp [forest, Forest.leaves, Leaf.encode, flattenResult, arrayTerm, Erlang.erlang.«=:=/2»]

end Elixir.BeamJQ.FlattenLawsTest
