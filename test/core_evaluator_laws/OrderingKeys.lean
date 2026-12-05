module

public import TraceVisit

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Resolver
open Erlang.erlang

theorem keyed_order_lowering_law (mode key : Term) :
    «keyed_order_collects_one_array_per_item:ensures/2» mode key = .ok Term.true := by
  simp [«keyed_order_collects_one_array_per_item:ensures/2», «order_filter/2», «map_filter/1», «=:=/2»]

def keyArray (keys : List Term) : Term := .tuple #[.atom "array", Term.list keys]

def collectKeyTrace : Trace → List Term → Trace
  | .done, reversed => .yield (keyArray reversed.reverse) .done
  | .yield key rest, reversed => collectKeyTrace rest (key :: reversed)
  | .read onValue onEOF, reversed =>
    .read (fun input => collectKeyTrace (onValue input) reversed) (collectKeyTrace onEOF reversed)

theorem collect_one_key_array (trace : Trace) (reversed source : List Term) :
    (collectKeyTrace trace reversed).consume source =
      let (keys, unread) := trace.consume source
      ([keyArray (reversed.reverse ++ keys)], unread) := by
  induction trace generalizing reversed source with
  | done => simp [collectKeyTrace, Trace.consume]
  | yield key rest ih =>
    simp only [collectKeyTrace, Trace.consume, ih, List.reverse_cons, List.append_assoc]
    cases rest.consume source
    rfl
  | read onValue onEOF ihValue ihEOF =>
    cases source with
    | nil => exact ihEOF reversed []
    | cons value rest => exact ihValue value reversed rest

def itemKeyArrays (key : Term → Trace) : List Term → List Term → List Term × List Term
  | [], source => ([], source)
  | item :: more, source =>
    let (keys, remaining) := (key item).consume source
    let (later, unread) := itemKeyArrays key more remaining
    (keyArray keys :: later, unread)

theorem keyed_order_threads_source (key : Term → Trace) (items source : List Term) :
    ((elementTrace items).bind fun item => collectKeyTrace (key item) []).consume source =
      itemKeyArrays key items source := by
  induction items generalizing source with
  | nil => rfl
  | cons item more ih =>
    simp only [elementTrace, Trace.bind, append_threads_source, collect_one_key_array, ih,
      itemKeyArrays, List.reverse_nil, List.nil_append]
    cases (key item).consume source
    rfl

theorem item_key_array_count (key : Term → Trace) (items source : List Term) :
    (itemKeyArrays key items source).1.length = items.length := by
  induction items generalizing source with
  | nil => rfl
  | cons item more ih =>
    simp only [itemKeyArrays]
    cases (key item).consume source
    simp [ih]

def keyEntry (pair : Term × Term) : Term := .tuple #[pair.1, pair.2]

theorem zip_key_entries (keys items : List Term) :
    Erlang.lists.«zip/3» (Term.list keys) (Term.list items) (.atom "trim") =
      .ok (Term.list ((keys.zip items).map keyEntry)) := by
  induction keys generalizing items with
  | nil =>
    cases items <;> unfold Erlang.lists.«zip/3» <;> rfl
  | cons key more ih =>
    cases items with
    | nil => unfold Erlang.lists.«zip/3»; rfl
    | cons item rest =>
      change Erlang.lists.«zip/3» (.cons key (Term.list more)) (.cons item (Term.list rest)) _ = _
      unfold Erlang.lists.«zip/3»
      simp only [ih, Lynx.Except.ok_bind, List.zip_cons_cons, List.map_cons, keyEntry, Term.list]
      rfl

theorem key_pairing_law (first second item : Term) :
    «key_pairing_keeps_positions:ensures/3» first second item = .ok Term.true := by
  change (Erlang.lists.«zip/3» (Term.list [first, second]) (Term.list [item]) (.atom "trim") >>=
    fun paired => «=:=/2» paired (Term.list [keyEntry (first, item)])) = _
  rw [zip_key_entries, Lynx.Except.ok_bind]
  simp [«=:=/2»]

theorem keyed_order_pairs_each_item (key : Term → Trace) (items source : List Term) :
    let (keys, _) := itemKeyArrays key items source
    Erlang.lists.«zip/3» (Term.list keys) (Term.list items) (.atom "trim") =
      .ok (Term.list ((keys.zip items).map keyEntry)) ∧
      ((keys.zip items).map Prod.snd) = items := by
  dsimp only
  refine ⟨zip_key_entries _ _, ?_⟩
  rw [List.map_snd_zip]
  simp [item_key_array_count]

end Elixir.BeamJQ.CoreEvaluatorLawsTest
