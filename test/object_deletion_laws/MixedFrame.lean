module

public import ArrayFrame

@[expose] public section

namespace Elixir.BeamJQ.ObjectDeletionLawsTest

open Lynx (Term Exception)
open Erlang.erlang
open Elixir.BeamJQ.ObjectDeletion

inductive ArrayView : Term → List Term → Prop
  | tagged (items : List Term) : ArrayView (taggedPath (Term.list items)) items
  | bare (items : List Term) : ArrayView (Term.list items) items

def BindingFrame (old new : Option Term) (edit : Term) : Prop :=
  edit ≠ remove →
    match old with
    | none => new = none
    | some value => ∃ updated, new = some updated ∧ Frame value updated edit

def FieldsFrame (before after changes : Entries) : Prop :=
  ∀ key, (lookup changes key = none → lookup after key = lookup before key) ∧
    BindingFrame (lookup before key) (lookup after key) ((lookup changes key).getD nothing)

theorem binding_identity (binding : Option Term) : BindingFrame binding binding nothing := by
  intro _
  cases binding with
  | none => rfl
  | some value => exact ⟨value, rfl, frame_no_edit value⟩

-- A failed lookup and a present null both skip descendant deletions.
theorem binding_null (binding : Option Term) (edit : Term) (nullValue : binding.getD nothing = nothing) :
    BindingFrame binding binding edit := by
  intro _
  cases binding with
  | none => rfl
  | some child =>
    have identity : child = nothing := nullValue
    subst child
    exact ⟨nothing, rfl, frame_null edit⟩

theorem nonempty_size_check (head : Term × Term) (tail : Entries) :
    (do let size ← «map_size/1» (.map (head :: tail)); «==/2» size (.integer 0)) =
      .ok Term.false := by
  simp [«map_size/1», List.eraseDupsBy_cons]
  omega

theorem empty_remap_child {value edit key rest mapped : Term}
    (found : «remap_child/4» value edit key rest = .ok (okTerm mapped)) :
    ∃ tail, «remap/3» value edit rest = .ok (okTerm tail) ∧ mapped = .cons key tail := by
  unfold «remap_child/4» at found
  obtain ⟨decision, child, found⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp found
  split at found
  · rename_i tail
    exact ⟨tail, child, by simpa [okTerm] using found.symm⟩
  · simp [okTerm] at found
  · cases found

private theorem probe_array {root : Term} {items : List Term} {index : Int} {value rest : Term}
    (array : ArrayView root items)
    (found : «at/2» (Term.list items) (.integer index) = .ok (okTerm value)) :
    «mixed_probe/2» root (.cons (.integer index) rest) = «mixed_probe/2» value rest := by
  cases array with
  | tagged =>
    conv => lhs; unfold «mixed_probe/2» taggedPath «probe_element/3»
    simp [found, okTerm]
  | bare =>
    cases items with
    | nil =>
      conv => lhs; unfold «mixed_probe/2» «probe_element/3»
      simp [Term.list, «is_list/1», «is_integer/1», found, okTerm, Term.true]
    | cons head tail =>
      conv => lhs; unfold «mixed_probe/2» «probe_element/3»
      simp [Term.list, «is_list/1», «is_integer/1», found, okTerm, Term.true]

private theorem remap_array_path {root : Term} {items : List Term}
    {path mapped : Term} {head : Term × Term} {tail : Entries}
    (array : ArrayView root items)
    (found : «remap/3» root (.map (head :: tail)) path = .ok (okTerm mapped)) :
    «remap_array/3» (Term.list items) (.map (head :: tail)) path = .ok (okTerm mapped) := by
  cases array with
  | tagged =>
    unfold «remap/3» taggedPath at found
    simpa [nonempty_size_check, Term.false] using found
  | bare =>
    cases items with
    | nil =>
      unfold «remap/3» at found
      simpa [Term.list, nonempty_size_check, «is_list/1», Term.true, Term.false] using found
    | cons head tail =>
      unfold «remap/3» at found
      simpa [Term.list, nonempty_size_check, «is_list/1», Term.true, Term.false] using found

theorem aligned_array_frame {root updated : Term} {before after : List Term}
    {head : Term × Term} {tail : Entries}
    (oldArray : ArrayView root before) (newArray : ArrayView updated after)
    (alignment : Aligned (.map (head :: tail)) 0 (-(before.length : Int)) before after) :
    Frame root updated (.map (head :: tail)) := by
  intro path mapped found
  have found := remap_array_path oldArray found
  unfold «remap_array/3» at found
  split at found
  · rename_i index rest originalFound
    simp only [length_list, «-/1», Lynx.Except.ok_bind] at found
    obtain ⟨result, focus, found⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp found
    split at found
    · rename_i child edit offset
      obtain ⟨output, _, oldItem, newItem, survives, outputIndex, rfl, _⟩ :=
        alignment.located index child edit offset focus
      obtain ⟨inner, remapped, rfl⟩ := empty_remap_child found
      rw [probe_array oldArray oldItem, probe_array newArray newItem]
      exact survives _ _ remapped
    · simp [okTerm] at found
    · cases found
  · simp [okTerm] at found

private def mixedBinding (binding : Option Term) (rest : Term) : Except Exception Term :=
  match binding with
  | none => .ok missing
  | some value => «mixed_probe/2» value rest

private theorem mixed_object_probe {root key rest : Term} {fields : Entries}
    (shape : Term.getMapKeys [.atom "__struct__", .atom "fields"] root =
      [.atom "Elixir.BeamJQ.Object", .map fields]) :
    «mixed_probe/2» root (.cons key rest) = mixedBinding (lookup fields key) rest := by
  have first := probe_object (key := key) (rest := .nil) shape
  cases root <;> try (simp [Term.getMapKeys] at shape)
  unfold «mixed_probe/2»
  simp only [«is_list/1», Term.false, Lynx.Except.andAlso_false, Lynx.Except.guard_eq,
    Lynx.Except.tryWith_ok, first]
  cases binding : lookup fields key <;>
    simp [mixedBinding, probeBinding, missing, «probe/2»]

theorem updated_object_frame {root updated : Term} {before after : Entries}
    {head : Term × Term} {tail : Entries}
    (original : Term.getMapKeys [.atom "__struct__", .atom "fields"] root =
      [.atom "Elixir.BeamJQ.Object", .map before])
    (result : Term.getMapKeys [.atom "__struct__", .atom "fields"] updated =
      [.atom "Elixir.BeamJQ.Object", .map after])
    (changes : FieldsFrame before after (Term.mapEntries (head :: tail))) :
    Frame root updated (.map (head :: tail)) := by
  intro path mapped found
  cases root with
  | map entries =>
    cases path with
    | cons key rest =>
      unfold «remap/3» at found
      simp only [nonempty_size_check, «is_list/1», Term.false,
        Lynx.Except.guard_eq, Lynx.Except.tryWith_ok, original] at found
      have old := map_get before key nothing
      have edit := map_get (head :: tail) key nothing
      change Elixir.Map.«get/2» (.map before) key = _ at old
      change Elixir.Map.«get/2» (.map (head :: tail)) key = _ at edit
      simp only [Pure.pure, Except.pure, Lynx.Except.tryWith_ok, old,
        Lynx.Except.ok_bind, edit] at found
      obtain ⟨newPath, routed, rfl⟩ := empty_remap_child found
      rw [mixed_object_probe original, mixed_object_probe result]
      have branch := (changes key).2
      change BindingFrame (lookup before key) (lookup after key)
        ((Term.mapLookup (Term.mapEntries (head :: tail)) key).getD nothing) at branch
      rw [Term.mapLookup_mapEntries] at branch
      have notRemove : (lookup (head :: tail) key).getD nothing ≠ remove := by
        intro removed
        rw [removed] at routed
        unfold «remap/3» remove at routed
        simp [okTerm] at routed
      cases previous : lookup before key with
      | none =>
        rw [previous] at branch
        rw [show lookup after key = none from branch notRemove]
        rfl
      | some child =>
        rw [previous] at branch routed
        obtain ⟨nextChild, binding, survives⟩ := branch notRemove
        rw [binding]
        exact survives _ _ routed
    | _ =>
      unfold «remap/3» at found
      simp [nonempty_size_check, «is_list/1», Term.false, okTerm] at found
  | _ => simp [Term.getMapKeys] at original
end Elixir.BeamJQ.ObjectDeletionLawsTest
