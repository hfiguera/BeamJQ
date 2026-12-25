module

public import Model

@[expose] public section

namespace Elixir.BeamJQ.ContainmentLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Matching
open Elixir.BeamJQ.ObjectLawsTest (pair)

variable {family : Family}

abbrev ChildRule (family : Family) (fuel depth : Nat) (child : Term → Term → Outcome) :=
  ∀ x y, (x = missing ∨ Supported family x) → Supported family y →
    (dispatch fuel).pure nested #[x, y, .integer depth] = .ok (answer (child x y))

variable {fuel depth : Nat} {child : Term → Term → Outcome}

private theorem search (rule : ChildRule family fuel depth child) (xs : List Term) (y : Term)
    (valid : ∀ x ∈ xs, Supported family x) (pattern : Supported family y) :
    «contains_item/4» (dispatch fuel) (.list xs) y (.integer depth) nested =
      .ok (answer (anyMatch xs fun x => child x y)) := by
  induction xs with
  | nil => unfold «contains_item/4»; rfl
  | cons x xs ih =>
    conv => lhs; unfold «contains_item/4»
    have step := rule x y (.inr (valid x List.mem_cons_self)) pattern
    have rest := ih (fun z hz => valid z (List.mem_cons_of_mem _ hz))
    simp only [step, Lynx.Except.ok_bind, anyMatch, List.foldr_cons]
    cases child x y with
    | none => rfl
    | some b => cases b <;> first | exact rest | rfl

theorem arrays (rule : ChildRule family fuel depth child) (xs ys : List Term)
    (valid : ∀ x ∈ xs, Supported family x) (pattern : ∀ y ∈ ys, Supported family y) :
    «contains_items/4» (dispatch fuel) (.list xs) (.list ys) (.integer depth) nested =
      .ok (answer (every ys fun y => anyMatch xs fun x => child x y)) := by
  induction ys with
  | nil => unfold «contains_items/4»; rfl
  | cons y ys ih =>
    conv => lhs; unfold «contains_items/4»
    have step := search rule xs y valid (pattern y List.mem_cons_self)
    have rest := ih (fun z hz => pattern z (List.mem_cons_of_mem _ hz))
    simp only [step, Lynx.Except.ok_bind, every, List.foldr_cons]
    cases anyMatch xs (fun x => child x y) with
    | none => rfl
    | some b => cases b <;> first | exact rest | rfl

theorem lookup_supported (fields : Fields) (key : Term)
    (valid : ∀ x ∈ fields.map Prod.snd, Supported family x) :
    lookup fields key = missing ∨ Supported family (lookup fields key) := by
  unfold lookup Term.mapLookup
  generalize h : List.find? _ fields = found
  cases found with
  | none => exact .inl rfl
  | some p => exact .inr (valid p.2 (List.mem_map_of_mem (List.mem_of_find?_eq_some h)))

private theorem get_field (fields : Fields) (key : Term) :
    Elixir.Map.«get/3» (.map fields) key (.atom "missing") = .ok (lookup fields key) := by
  unfold Elixir.Map.«get/3» lookup
  simp only [Term.getMapKeys_map]
  cases h : Term.mapLookup fields key <;> simp [h, missing]

theorem objects (rule : ChildRule family fuel depth child) (fields requests : Fields)
    (valid : ∀ x ∈ fields.map Prod.snd, Supported family x)
    (pattern : ∀ e ∈ requests, Supported family e.2) :
    «contains_fields/4» (dispatch fuel) (.map fields) (.list (requests.map pair)) (.integer depth) nested =
      .ok (answer (every requests fun e => child (lookup fields e.1) e.2)) := by
  induction requests with
  | nil => unfold «contains_fields/4»; rfl
  | cons e es ih =>
    have step := rule _ _ (lookup_supported fields e.1 valid) (pattern e List.mem_cons_self)
    have rest := ih (fun p hp => pattern p (List.mem_cons_of_mem _ hp))
    conv => lhs; unfold «contains_fields/4»
    simp only [List.map_cons, Term.list, pair, get_field, Lynx.Except.ok_bind, step, every, List.foldr_cons]
    cases child (lookup fields e.1) e.2 with
    | none => rfl
    | some b => cases b <;> first | exact rest | rfl

end Elixir.BeamJQ.ContainmentLawsTest
