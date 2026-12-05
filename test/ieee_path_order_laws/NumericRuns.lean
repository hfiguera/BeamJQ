module

public import NumericIndices
public import RunModel

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.OrderRuns
open Elixir.BeamJQ.OrderRunsLawsTest

def numericGroups (model : NumericOrder Numeric) : List (Numeric × Term) → List (List Term)
  | [] => []
  | (key, value) :: rest =>
    let same := fun entry : Numeric × Term => numericMatches model key entry.1
    (value :: (rest.takeWhile same).map Prod.snd) :: numericGroups model (rest.dropWhile same)
termination_by pairs => pairs.length
decreasing_by
  have length := (List.dropWhile_sublist same (l := rest)).length_le
  change (rest.dropWhile same).length < rest.length + 1
  exact Nat.lt_succ_of_le length

def numericEntries (model : NumericOrder Numeric) (pairs : List (Numeric × Term)) :
    List (Term × Term) :=
  pairs.map fun (key, value) => (model.encode key, value)

private theorem numeric_runs (depth : Nat) (model : NumericOrder Numeric) (pairs : List (Numeric × Term)) :
    Runs (comparisonDispatch depth) equalityCallback (numericEntries model pairs) (numericGroups model pairs) := by
  cases pairs with
  | nil =>
    rw [numericGroups]
    exact .empty
  | cons entry rest =>
    obtain ⟨key, value⟩ := entry
    let same := fun entry : Numeric × Term => numericMatches model key entry.1
    let inside := rest.takeWhile same
    let outside := rest.dropWhile same
    have length := (List.dropWhile_sublist same (l := rest)).length_le
    have restRuns := numeric_runs depth model outside
    have joins : inside ++ outside = rest := List.takeWhile_append_dropWhile
    have matchesInside : ∀ entry ∈ numericEntries model inside,
        (comparisonDispatch depth).pure equalityCallback #[model.encode key, entry.1] = .ok Term.true := by
      intro entry member
      obtain ⟨pair, belongs, rfl⟩ := List.mem_map.mp member
      have yes : same pair = true := List.all_eq_true.mp List.all_takeWhile pair belongs
      exact (numeric_equality_callback depth model key pair.1).trans (by rw [show numericMatches model key pair.1 = true from yes]; rfl)
    have boundary : stopped (comparisonDispatch depth) equalityCallback (model.encode key)
        (numericEntries model outside) := by
      have next := List.head?_dropWhile_not same rest
      change stopped (comparisonDispatch depth) equalityCallback (model.encode key)
        (numericEntries model (rest.dropWhile same))
      cases remaining : rest.dropWhile same with
      | nil => trivial
      | cons pair tail =>
        rw [remaining] at next
        change same pair = false at next
        change (comparisonDispatch depth).pure equalityCallback #[model.encode key, model.encode pair.1] = .ok Term.false
        exact (numeric_equality_callback depth model key pair.1).trans (by rw [show numericMatches model key pair.1 = false from next]; rfl)
    have run := Runs.run matchesInside boundary restRuns (first := value)
    rw [numericGroups]
    change Runs (comparisonDispatch depth) equalityCallback ((model.encode key, value) :: numericEntries model rest)
      ((value :: inside.map Prod.snd) :: numericGroups model outside)
    have encoded : numericEntries model inside ++ numericEntries model outside = numericEntries model rest := by
      unfold numericEntries
      rw [← List.map_append, joins]
    have sameValues : (numericEntries model inside).map Prod.snd = inside.map Prod.snd := by
      exact List.map_map
    simpa only [List.cons_append, encoded, sameValues] using run
termination_by pairs.length
decreasing_by
  change outside.length < rest.length + 1
  exact Nat.lt_succ_of_le length

theorem numeric_collection_matches_runs (depth : Nat) (model : NumericOrder Numeric)
    (pairs : List (Numeric × Term)) (group : Bool) :
    «collect/3» (comparisonDispatch depth) (runMode group)
      (entriesTerm (numericEntries model pairs)) equalityCallback =
      .ok (Term.list ((numericGroups model pairs).map (runValue group))) :=
  collects_runs_in_order _ _ _ _ (numeric_runs depth model pairs) group []

theorem numeric_runs_law (depth : Nat) (first second third : Term) :
    Lynx.apply «numeric_runs_keep_first_signed_zero:ensures/3» Erlang.program.fun_table depth first second third =
      .ok Term.true := by
  let pairs : List (MixedNumber × Term) :=
    [(.wrapped ⟨true, 0, 0⟩, first), (wrappedZero, second), (.positiveInfinity, third)]
  let entries := entriesTerm (numericEntries mixedOrder pairs)
  have groups : numericGroups mixedOrder pairs = [[first, second], [third]] := by
    have equal : numericMatches mixedOrder (.wrapped ⟨true, 0, 0⟩) wrappedZero = true := by
      simp [numericMatches, mixedOrder, mixedNumericOrder, MixedNumber.double, wrappedZero, doubleOrder,
        floatOrder, compareOfLessAndEq]
    have different : numericMatches mixedOrder (.wrapped ⟨true, 0, 0⟩) .positiveInfinity = false := rfl
    simp [pairs, numericGroups, equal, different]
  have grouped := numeric_collection_matches_runs depth mixedOrder pairs true
  have unique := numeric_collection_matches_runs depth mixedOrder pairs false
  rw [groups] at grouped unique
  unfold Lynx.apply «numeric_runs_keep_first_signed_zero:ensures/3»
  change («collect/3» (comparisonDispatch depth) (runMode true) entries equalityCallback >>= _) = _
  rw [grouped, Lynx.Except.ok_bind]
  change («collect/3» (comparisonDispatch depth) (runMode false) entries equalityCallback >>= _) = _
  rw [unique]
  simp [runValue, Erlang.erlang.«=:=/2»]

end Elixir.BeamJQ.IEEEPathOrderLawsTest
