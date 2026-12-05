module

public import Elixir.BeamJQ.ObjectLawsTest
public import Elixir.BeamJQ.Object
public import Elixir.BeamJQ.Value
public import Elixir.Enum
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.ObjectLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Object
open Elixir.BeamJQ.Value
open Erlang.erlang
open Lynx.Term.Bitstring

def orderedObject (fields : Term) (descending : List Term) : Term :=
  .map [
    (.atom "reverse_keys", .list descending),
    (.atom "fields", fields),
    (.atom "__struct__", .atom "Elixir.BeamJQ.Object")
  ]

private theorem reverse_list (left right : List Term) :
    Erlang.lists.«reverse/2» (.list left) (.list right) = .ok (.list (left.reverse ++ right)) := by
  induction left generalizing right with
  | nil => rfl
  | cons key rest ih =>
    rw [List.reverse_cons, List.append_assoc]
    exact ih (key :: right)

inductive EachMapped (dispatch : Dispatcher) (callback : Term) : List Term → List Term → Prop
  | nil : EachMapped dispatch callback [] []
  | cons {input output inputs outputs}
      (observed : dispatch.pure callback #[input] = .ok output)
      (remaining : EachMapped dispatch callback inputs outputs) :
      EachMapped dispatch callback (input :: inputs) (output :: outputs)

theorem list_map (dispatch : Dispatcher) (callback : Term) (inputs outputs : List Term)
    (kind : «is_function/2» callback (.integer 1) = .ok Term.true)
    (evaluated : EachMapped dispatch callback inputs outputs) :
    Elixir.Enum.«map/2» dispatch (.list inputs) callback = .ok (.list outputs) := by
  have loop : Elixir.Enum.«-map/2-lists^map/1-/2» dispatch (.list inputs) callback =
      .ok (.list outputs) := by
    induction evaluated with
    | nil =>
      unfold Elixir.Enum.«-map/2-lists^map/1-/2»
      simp [kind, Term.true]
    | cons observed _ ih =>
      rw [Elixir.Enum.«-map/2-lists^map/1-/2»]
      simp [Term.list, observed, ih]
  cases inputs <;>
    unfold Elixir.Enum.«map/2» <;>
    simp [Term.list, «is_list/1», Term.true] at loop ⊢ <;>
    exact loop

def entryGetter (fields : Term) : Term :=
  .function false "Elixir.BeamJQ.Object" "-entries/1-fun-0-" 1 #[fields]

def entryKey : Term := .function false "Elixir.BeamJQ.Value" "-keys_unsorted/1-fun-0-" 1 #[]

def pair (entry : Term × Term) : Term := .tuple #[entry.1, entry.2]

theorem ordered_entries (depth : Nat) (fields : Term) (entries : List (Term × Term))
    (found : ∀ entry ∈ entries, «map_get/2» entry.1 fields = .ok entry.2) :
    «entries/1» (Dispatcher.ofTable Erlang.program.fun_table depth)
      (orderedObject fields (entries.map Prod.fst).reverse) =
      .ok (.list (entries.map pair)) := by
  have keys : Elixir.BeamJQ.Object.«keys/1» (orderedObject fields (entries.map Prod.fst).reverse) =
      .ok (.list (entries.map Prod.fst)) := by
    change Erlang.lists.«reverse/2» (.list (entries.map Prod.fst).reverse) (.list []) = _
    rw [reverse_list]
    simp
  unfold «entries/1»
  change (Elixir.BeamJQ.Object.«keys/1» (orderedObject fields (entries.map Prod.fst).reverse) >>= _) = _
  rw [keys, Lynx.Except.ok_bind]
  clear keys
  apply list_map _ (entryGetter fields) _ _ (by rfl)
  induction entries with
  | nil => exact .nil
  | cons entry rest ih =>
    apply EachMapped.cons _ (ih (fun x member => found x (List.mem_cons_of_mem _ member)))
    unfold entryGetter
    rw [Erlang.program.«Elixir.BeamJQ.Object:-entries/1-fun-0-/1».pure]
    simp [«-entries/1-fun-0-/2», pair, found entry List.mem_cons_self]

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

def key (byte : UInt8) : Term := .bitstring ⟨#[byte]⟩ 0 (valid_aligned _)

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
