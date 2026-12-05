module

public import Elixir.BeamJQ.Flatten
public import OrderedEntries
public import Traversal

@[expose] public section

namespace Elixir.BeamJQ.Verification.C09LawsTest

open Lynx (Dispatcher Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Flatten
open Elixir.BeamJQ.FlattenLawsTest
open Elixir.BeamJQ.ObjectLawsTest
open Erlang.erlang

def flattenDispatch (fuel : Nat) : Dispatcher := Dispatcher.ofTable Erlang.program.fun_table fuel
def depthCallback : Term := .function false "Elixir.BeamJQ.Flatten" "decrease" 1 #[]
private def valueGetter : Term := .function false "Elixir.BeamJQ.Flatten" "-run/2-fun-0-" 1 #[]

private theorem maps_entry_values (fuel : Nat) (entries : List (Term × Term)) :
    Elixir.Enum.«map/2» (flattenDispatch fuel) (Term.list (entries.map pair)) valueGetter =
      .ok (Term.list (entries.map Prod.snd)) := by
  apply list_map _ _ _ _ (by rfl)
  induction entries with
  | nil => exact .nil
  | cons entry rest ih =>
    apply EachMapped.cons _ ih
    unfold flattenDispatch valueGetter
    rw [Erlang.program.«Elixir.BeamJQ.Flatten:-run/2-fun-0-/1».pure]
    rfl

-- Ordered objects offer their field values to the very same depth-first traversal as arrays.
theorem flatten_ordered_object_uses_array_traversal (fuel : Nat) (fields depth : Term)
    (entries : List (Term × Term))
    (found : ∀ entry ∈ entries, «map_get/2» entry.1 fields = .ok entry.2) :
    «run/2» (flattenDispatch fuel) (orderedObject fields (entries.map Prod.fst).reverse) depth =
      «run/2» (flattenDispatch fuel) (Term.list (entries.map Prod.snd)) depth := by
  conv => lhs; unfold «run/2»
  change (do
    let members ← Elixir.BeamJQ.Object.«entries/1» (flattenDispatch fuel)
      (orderedObject fields (entries.map Prod.fst).reverse)
    let values ← Elixir.Enum.«map/2» (flattenDispatch fuel) members valueGetter
    «run/2» (flattenDispatch fuel) values depth) = _
  have loaded : Elixir.BeamJQ.Object.«entries/1» (flattenDispatch fuel)
      (orderedObject fields (entries.map Prod.fst).reverse) =
        .ok (Term.list (entries.map pair)) := ordered_entries fuel fields entries found
  rw [loaded, Lynx.Except.ok_bind, maps_entry_values fuel entries, Lynx.Except.ok_bind]

theorem flatten_consumes_values_in_entry_order (fuel : Nat) (fields depth : Term)
    (entries : List (Term × Term)) (leaves : List Term)
    (found : ∀ entry ∈ entries, «map_get/2» entry.1 fields = .ok entry.2)
    (walk : FlattenItems (flattenDispatch fuel) depthCallback depth (entries.map Prod.snd) leaves) :
    «run/2» (flattenDispatch fuel) (orderedObject fields (entries.map Prod.fst).reverse) depth =
      .ok (flattenResult leaves) := by
  rw [flatten_ordered_object_uses_array_traversal fuel fields depth entries found]
  have result := flatten_visits_leaves_in_order (flattenDispatch fuel) depthCallback depth _ _ walk
  cases values : entries.map Prod.snd <;> unfold «run/2» <;> rw [values] at result <;> exact result

theorem flatten_ordered_forest (fuel : Nat) (fields : Term) (entries : List (Term × Term))
    (forest : Forest) (values : entries.map Prod.snd = forest.encode)
    (found : ∀ entry ∈ entries, «map_get/2» entry.1 fields = .ok entry.2) :
    «run/2» (flattenDispatch fuel) (orderedObject fields (entries.map Prod.fst).reverse) unbounded =
      .ok (flattenResult forest.leaves) := by
  apply flatten_consumes_values_in_entry_order _ _ _ _ _ found
  rw [values]
  exact unbounded_walk _ _ forest

end Elixir.BeamJQ.Verification.C09LawsTest
