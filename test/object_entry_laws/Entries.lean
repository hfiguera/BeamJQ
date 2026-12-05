module

public import Elixir.BeamJQ.ObjectLawsTest
public import OrderedEntries
public import Elixir.BeamJQ.Value

@[expose] public section

namespace Elixir.BeamJQ.ObjectLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Object
open Elixir.BeamJQ.Value
open Erlang.erlang
open Lynx.Term.Bitstring

def entryKey : Term := .function false "Elixir.BeamJQ.Value" "-keys_unsorted/1-fun-0-" 1 #[]

theorem ordered_keys_follow_insertion (depth : Nat) (fields : Term) (entries : List (Term × Term))
    (found : ∀ entry ∈ entries, «map_get/2» entry.1 fields = .ok entry.2) :
    «keys_unsorted/1» (Dispatcher.ofTable Erlang.program.fun_table depth)
      (orderedObject fields (entries.map Prod.fst).reverse) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "array", .list (entries.map Prod.fst)]]) := by
  unfold «keys_unsorted/1»
  change («entries/1» _ (orderedObject fields (entries.map Prod.fst).reverse) >>= _) = _
  rw [ordered_entries depth fields entries found, Lynx.Except.ok_bind]
  change (Elixir.Enum.«map/2» _ (.list (entries.map pair)) entryKey >>= _) = _
  have mapped : Elixir.Enum.«map/2» (Dispatcher.ofTable Erlang.program.fun_table depth)
      (.list (entries.map pair)) entryKey = .ok (.list (entries.map Prod.fst)) := by
    clear found
    apply list_map _ _ _ _ (by rfl)
    induction entries with
    | nil => exact .nil
    | cons entry rest ih =>
      apply EachMapped.cons _ ih
      unfold entryKey
      rw [Erlang.program.«Elixir.BeamJQ.Value:-keys_unsorted/1-fun-0-/1».pure]
      rfl
  rw [mapped]
  rfl

theorem ordered_key_law (first second : Term) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «keys_unsorted_follows_insertion_order:ensures/2» Erlang.program.fun_table depth
        first second = .ok Term.true := by
  refine ⟨0, fun depth _ => ?_⟩
  let fields := Term.map [(key 97, second), (key 122, first)]
  let entries := [(key 122, first), (key 97, second)]
  have loaded : ∀ entry ∈ entries, «map_get/2» entry.1 fields = .ok entry.2 := by
    intro entry member
    simp [entries, List.mem_cons] at member
    rcases member with rfl | rfl <;> rfl
  unfold «keys_unsorted_follows_insertion_order:ensures/2» Lynx.apply
  change («keys_unsorted/1» (Dispatcher.ofTable Erlang.program.fun_table depth)
    (orderedObject fields (entries.map Prod.fst).reverse) >>= _) = _
  rw [ordered_keys_follow_insertion depth fields entries loaded, Lynx.Except.ok_bind]
  simp [entries, key, «=:=/2»]

end Elixir.BeamJQ.ObjectLawsTest
