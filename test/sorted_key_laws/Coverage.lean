module

public import NativeSort
public import Elixir.BeamJQ.Value

@[expose] public section

namespace Elixir.BeamJQ.ObjectLawsTest

open Lynx (Term)
open Erlang.erlang

def exposedKeys (entries : List (Term × Term)) : List Term :=
  (Term.mapEntries entries).map Prod.fst

def keyArray (keys : List Term) : Term :=
  .tuple #[.atom "ok", .tuple #[.atom "array", .list keys]]

theorem production_keys_uses_native_sort (object : Term) (entries : List (Term × Term))
    (isMap : «is_map/1» object = .ok Term.true)
    (lookup : Elixir.BeamJQ.Object.«fields/1» object = .ok (.map entries)) :
    Elixir.BeamJQ.Value.«keys/1» object =
      (Erlang.lists.«sort/1» (.list (exposedKeys entries)) >>= fun sorted =>
        .ok (.tuple #[.atom "ok", .tuple #[.atom "array", sorted]])) := by
  cases object <;> simp [«is_map/1», Term.true, Term.false] at isMap
  rename_i objectFields
  unfold Elixir.BeamJQ.Value.«keys/1»
  change (Elixir.BeamJQ.Object.«fields/1» (.map objectFields) >>= _) = _
  rw [lookup, Lynx.Except.ok_bind]
  change (Erlang.maps.«keys/1» (.map entries) >>= _) = _
  have keys : Erlang.maps.«keys/1» (.map entries) = .ok (.list (exposedKeys entries)) := rfl
  rw [keys, Lynx.Except.ok_bind]
  have native (items : List Term) :
      Elixir.Enum.«sort/1» (.list items) = Erlang.lists.«sort/1» (.list items) := by
    cases items <;> rfl
  rw [native]
  rfl

theorem object_keys_preserve_field_names (object : Term) (entries : List (Term × Term))
    (isMap : «is_map/1» object = .ok Term.true)
    (lookup : Elixir.BeamJQ.Object.«fields/1» object = .ok (.map entries)) (sorted : List Term)
    (evaluated : Elixir.BeamJQ.Value.«keys/1» object = .ok (keyArray sorted)) :
    sorted.Perm (exposedKeys entries) := by
  rw [production_keys_uses_native_sort object entries isMap lookup] at evaluated
  obtain ⟨out, result, preserves⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp evaluated
  simp [keyArray] at preserves
  subst out
  simp only [Erlang.lists.«sort/1», Term.properList?_list, Except.ok.injEq] at result
  have same := congrArg Term.properList? result
  simp only [Term.properList?_list, Option.some.injEq] at same
  rw [← same]
  exact Term.sort_perm _

end Elixir.BeamJQ.ObjectLawsTest
