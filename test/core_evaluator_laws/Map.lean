module

public import Streaming
public import Elixir.BeamJQ.Resolver
public import Elixir.BeamJQ.Object
public import Elixir.BeamJQ.CoreEvaluatorLawsTest

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core
open Elixir.BeamJQ.Resolver
open Erlang.erlang

theorem map_lowering_law (filter : Term) : «lowers_map:ensures/1» filter = .ok Term.true := by
  simp [«lowers_map:ensures/1», «map_filter/1», «=:=/2»]

theorem object_item_law (key next rest fields pipeline pending context : Term)
    (required : «object_item_preserves_cursor:requires/7» key next rest fields pipeline pending context =
      .ok Term.true) :
    «object_item_preserves_cursor:ensures/7» key next rest fields pipeline pending context = .ok Term.true := by
  unfold «object_item_preserves_cursor:requires/7» «is_map_key/2» at required
  cases fields <;> simp [Term.true, Term.false] at required
  rename_i entries
  obtain ⟨candidate, ⟨value, member⟩, equal⟩ := required
  unfold «object_item_preserves_cursor:ensures/7» «object_item/5» «map_get/2»
  have present : ∃ hit, entries.find? (fun entry => Term.equalExact (key.fuel entry.1) key entry.1) = some hit := by
    cases found : entries.find? (fun entry => Term.equalExact (key.fuel entry.1) key entry.1) with
    | none =>
      have absent := List.find?_eq_none.mp found (candidate, value) member
      simp [equal] at absent
    | some hit => exact ⟨hit, rfl⟩
  obtain ⟨hit, found⟩ := present
  simp at found
  simp [found, «=:=/2»]

theorem object_key_order_law (first second : Term) :
    «object_keys_read_in_insertion_order:ensures/2» first second = .ok Term.true := by
  change «=:=/2» (Term.list [first, second]) (Term.list [first, second]) = _
  simp [«=:=/2»]

def objectResume (keys fields pipeline context : Term) : Term :=
  .tuple #[.atom "constructed_items", .tuple #[keys, fields], pipeline, context]

inductive ObjectVisits (fields pipeline pending context : Term) : List Term → List (Term × Term) → Prop
  | empty : ObjectVisits fields pipeline pending context [] []
  | last {key value : Term}
      (step : «object_item/5» (Term.list [key]) fields pipeline pending context =
        .ok (.tuple #[key, value, pending])) :
      ObjectVisits fields pipeline pending context [key] [(key, value)]
  | more {key next value : Term} {rest : List Term} {visited : List (Term × Term)}
      (step : «object_item/5» (Term.list (key :: next :: rest)) fields pipeline pending context =
        .ok (.tuple #[key, value, .cons (objectResume (Term.list (next :: rest)) fields pipeline context) pending]))
      (remaining : ObjectVisits fields pipeline pending context (next :: rest) visited) :
      ObjectVisits fields pipeline pending context (key :: next :: rest) ((key, value) :: visited)

theorem object_cursor_respects_key_order (keys : List Term) (lookup : Term → Term)
    (fields pipeline pending context : Term)
    (present : ∀ key ∈ keys, «map_get/2» key fields = .ok (lookup key)) :
    ObjectVisits fields pipeline pending context keys (keys.map fun key => (key, lookup key)) := by
  induction keys with
  | nil => exact .empty
  | cons key rest ih =>
    have entry := present key List.mem_cons_self
    cases rest with
    | nil =>
      apply ObjectVisits.last
      simp [«object_item/5», entry]
    | cons next rest =>
      apply ObjectVisits.more _ (ih (fun candidate member => present candidate (List.mem_cons_of_mem _ member)))
      simp [«object_item/5», Term.list, objectResume, entry]

private theorem reverse_over (keys tail : List Term) :
    Erlang.lists.«reverse/2» (Term.list keys) (Term.list tail) = .ok (Term.list (keys.reverse ++ tail)) := by
  induction keys generalizing tail with
  | nil => rfl
  | cons key rest ih =>
    simpa [Term.list, Erlang.lists.«reverse/2», List.reverse_cons, List.append_assoc] using ih (key :: tail)

def constructedObject (reverseKeys : List Term) (fields : Term) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.BeamJQ.Object"),
    (.atom "reverse_keys", Term.list reverseKeys), (.atom "fields", fields)]

theorem constructed_cursor_uses_insertion_order (reverseKeys : List Term) (lookup : Term → Term)
    (fields pipeline pending context : Term)
    (present : ∀ key ∈ reverseKeys, «map_get/2» key fields = .ok (lookup key)) :
    Elixir.BeamJQ.Object.«keys/1» (constructedObject reverseKeys fields) = .ok (Term.list reverseKeys.reverse) ∧
      ObjectVisits fields pipeline pending context reverseKeys.reverse
        (reverseKeys.reverse.map fun key => (key, lookup key)) := by
  constructor
  · unfold Elixir.BeamJQ.Object.«keys/1»
    change Erlang.lists.«reverse/2» (Term.list reverseKeys) (Term.list []) = _
    simpa using reverse_over reverseKeys []
  · exact object_cursor_respects_key_order _ _ _ _ _ _ (by simpa using present)

def elementTrace : List Term → Trace
  | [] => .done
  | value :: rest => .yield value (elementTrace rest)

def mapTrace (filter : Term → Trace) : List Term → Trace
  | [] => .done
  | value :: rest => (filter value).append (mapTrace filter rest)

def mappedResults (filter : Term → Trace) : List Term → List Term → List Term × List Term
  | [], source => ([], source)
  | value :: rest, source =>
    let (outputs, remaining) := (filter value).consume source
    let (later, unread) := mappedResults filter rest remaining
    (outputs ++ later, unread)

theorem append_threads_source (left right : Trace) (source : List Term) :
    (left.append right).consume source =
      let (outputs, remaining) := left.consume source
      let (later, unread) := right.consume remaining
      (outputs ++ later, unread) := by
  induction left generalizing source with
  | done =>
    simp [Trace.append, Trace.consume]
  | yield value tail ih =>
    simp only [Trace.append, Trace.consume, ih]
    rcases tail.consume source with ⟨outputs, remaining⟩
    rcases right.consume remaining with ⟨later, unread⟩
    rfl
  | read onValue onEOF ihValue ihEOF =>
    cases source with
    | nil => exact ihEOF []
    | cons value remaining => exact ihValue value remaining

theorem map_pipe_keeps_all_results (values : List Term) (filter : Term → Trace) (source : List Term) :
    ((elementTrace values).bind filter).consume source = mappedResults filter values source := by
  have ordered : (elementTrace values).bind filter = mapTrace filter values := by
    induction values with
    | nil => rfl
    | cons head tail ih => simp [elementTrace, Trace.bind, mapTrace, ih]
  rw [ordered]
  clear ordered
  induction values generalizing source with
  | nil => rfl
  | cons head tail ih =>
    rw [mapTrace, append_threads_source]
    simp [mappedResults, ih]

end Elixir.BeamJQ.CoreEvaluatorLawsTest
