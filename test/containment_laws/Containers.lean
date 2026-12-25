module

public import Scans

@[expose] public section

namespace Elixir.BeamJQ.ContainmentLawsTest

open Lynx (Term)
open Elixir.BeamJQ.ObjectLawsTest (pair orderedObject ordered_entries)
open Elixir.BeamJQ.Containment Elixir.BeamJQ.Object
open Elixir.BeamJQ.StringContainmentLawsTest (bytesTerm)
open Erlang.erlang

variable {family : Family}

def Kind.encode : Kind → Term
  | .null => bytesTerm [110,117,108,108]
  | .no => Term.false
  | .yes => Term.true
  | .number => bytesTerm [110,117,109,98,101,114]
  | .string => bytesTerm [115,116,114,105,110,103]
  | .array => bytesTerm [97,114,114,97,121]
  | .object => bytesTerm [111,98,106,101,99,116]

theorem kind_of_node (v : Node) : «kind/1» v.encode = .ok v.kind.encode := by
  cases v with
  | computed d => cases d <;> rfl
  | decimal _ _ neg _ => cases neg <;> rfl
  | array tagged items => cases tagged <;> cases items <;> rfl
  | object fields order => cases order <;> rfl
  | _ => rfl

theorem kind_test (a b : Kind) :
    «==/2» a.encode b.encode = .ok (if a = b then Term.true else Term.false) := by
  cases a <;> cases b <;> rfl

private theorem object_fields (fields : Fields) (order : Option (List Term))
    (valid : (Node.object fields order).Valid family) :
    «fields/1» (Node.object fields order).encode = .ok (.map fields) := by
  cases order with
  | some => rfl
  | none =>
    change Term.mapLookup fields (.atom "__struct__") = none at valid
    simp [«fields/1», Node.encode, Term.getMapKeys_map, valid]

private theorem object_entries (fuel : Nat) (fields : Fields) (order : Option (List Term))
    (valid : (Node.object fields order).Valid family) :
    «entries/1» (dispatch fuel) (Node.object fields order).encode =
      .ok (.list ((entries fields order).map pair)) := by
  cases order with
  | none =>
    change Term.mapLookup fields (.atom "__struct__") = none at valid
    simp [«entries/1», Node.encode, Term.getMapKeys_map, valid]
    rfl
  | some keys =>
    have found : ∀ e ∈ entries fields (some keys), «map_get/2» e.1 (.map fields) = .ok e.2 := by
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      have hit : (Term.mapLookup fields k).isSome := valid k hk
      cases h : Term.mapLookup fields k <;> simp [h, «map_get/2», lookup] at hit ⊢
    simpa [entries, Node.encode, Function.comp_def] using
      ordered_entries fuel (.map fields) (entries fields (some keys)) found

private theorem entry_values (fields : Fields) (order : Option (List Term))
    (valid : (Node.object fields order).Valid family) (kids : ∀ x ∈ fields.map Prod.snd, Supported family x) :
    ∀ e ∈ entries fields order, Supported family e.2 := by
  intro e he
  cases order with
  | none => exact kids _ (List.mem_map_of_mem (Term.mem_of_mem_mapEntries he))
  | some keys =>
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hit : (Term.mapLookup fields k).isSome := valid k hk
    change Supported family (lookup fields k)
    unfold lookup Term.mapLookup at *
    generalize h : List.find? _ fields = hitEntry at hit ⊢
    cases hitEntry with
    | none => contradiction
    | some p =>
      have ok := kids p.2 (List.mem_map_of_mem (List.mem_of_find?_eq_some h))
      exact ok

variable {fuel depth : Nat} {child : Term → Term → Outcome}

theorem array_step (rule : ChildRule family fuel (depth+1) child) (a b : Bool) (xs ys : List Term)
    (valid : ∀ x ∈ xs, Supported family x) (pattern : ∀ y ∈ ys, Supported family y) :
    «contains/4» (dispatch fuel) Kind.array.encode (Node.array a xs).encode (Node.array b ys).encode
      (.integer depth) = .ok (answer (compareNode child (.array a xs) (.array b ys))) := by
  have items (tag : Bool) (values : List Term) :
      «items/1» (Node.array tag values).encode = .ok (.list values) := by
    cases tag <;> cases values <;> rfl
  unfold «contains/4»
  change («items/1» (Node.array a xs).encode >>= _) = _
  rw [items, Lynx.Except.ok_bind, items, Lynx.Except.ok_bind, «+/2_integers», Lynx.Except.ok_bind]
  exact arrays rule xs ys valid pattern

theorem object_step (rule : ChildRule family fuel (depth+1) child) (fields requests : Fields)
    (a b : Option (List Term)) (valid : (Node.object fields a).Valid family)
    (pattern : (Node.object requests b).Valid family)
    (left : ∀ x ∈ fields.map Prod.snd, Supported family x) (right : ∀ x ∈ requests.map Prod.snd, Supported family x) :
    «contains/4» (dispatch fuel) Kind.object.encode (Node.object fields a).encode
      (Node.object requests b).encode (.integer depth) =
      .ok (answer (compareNode child (.object fields a) (.object requests b))) := by
  unfold «contains/4»
  change («fields/1» (Node.object fields a).encode >>= _) = _
  rw [object_fields fields a valid, Lynx.Except.ok_bind, object_entries fuel requests b pattern,
    Lynx.Except.ok_bind, «+/2_integers», Lynx.Except.ok_bind]
  exact objects rule fields _ left (entry_values requests b pattern right)

end Elixir.BeamJQ.ContainmentLawsTest
