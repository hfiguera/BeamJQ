module

public import Inside

@[expose] public section

namespace Elixir.BeamJQ.ContainmentLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Containment

theorem every_success (xs : List α) (p : α → Outcome) :
    every xs p = some true ↔ ∀ x ∈ xs, p x = some true := by
  induction xs with
  | nil => simp [every]
  | cons x xs ih =>
    unfold every at ih ⊢
    cases h : p x with
    | none => simp [h]
    | some b => cases b <;> simp [h, ih]

-- A later error is irrelevant once a witness was found. An earlier one
-- prevents that witness from being reached.
theorem first_success (xs : List α) (p : α → Outcome) :
    anyMatch xs p = some true ↔
      ∃ before x after, xs = before ++ x :: after ∧
        (∀ z ∈ before, p z = some false) ∧ p x = some true := by
  induction xs with
  | nil => simp [anyMatch]
  | cons x xs ih =>
    have step : anyMatch (x :: xs) p =
        if p x = some false then anyMatch xs p else p x := rfl
    rw [step]
    constructor
    · split
      · rename_i miss
        intro matched
        obtain ⟨before, y, after, split, prev, hit⟩ := ih.mp matched
        exact ⟨x :: before, y, after, by simp [split], by simpa [miss] using prev, hit⟩
      · intro hit
        exact ⟨[], x, xs, rfl, by simp, hit⟩
    · rintro ⟨before, y, after, split, prev, hit⟩
      cases before with
      | nil =>
        cases split
        simp [hit]
      | cons a before =>
        cases split
        rw [ite_eq_left (prev _ List.mem_cons_self)]
        exact ih.mpr ⟨before, y, after, rfl, fun z hz => prev z (List.mem_cons_of_mem _ hz), hit⟩

private theorem success (v : Outcome) : (Except.ok (ε := Lynx.Exception) (result v) = .ok (result (some true))) ↔
      v = some true := by
    cases v with
    | none => simp [result, answer, Term.true]
    | some b => cases b <;> simp [result, answer, Term.true, Term.false]

def Witness (xs : List Term) (y : Term) : Prop :=
  ∃ before x after, xs = before ++ x :: after ∧
    (∀ z ∈ before, matchesAt 10000 z y = some false) ∧ matchesAt 10000 x y = some true

-- Each request chooses its own witness in the original list, even for duplicates.
theorem array_success (fuel : Nat) (enough : 10000 < fuel) (family : Family)
    (a b : Bool) (xs ys : List Term)
    (left : ∀ x ∈ xs, Supported family x) (right : ∀ y ∈ ys, Supported family y) :
    «check/2» (dispatch fuel) (Node.array a xs).encode (Node.array b ys).encode =
      .ok (result (some true)) ↔ ∀ y ∈ ys, Witness xs y := by
  rw [check_nodes (family := family) fuel enough (.array a xs) (.array b ys) rfl trivial trivial left right, compareNode]
  rw [success, every_success]
  simp only [first_success, Witness]

theorem object_success (fuel : Nat) (enough : 10000 < fuel) {family : Family}
    (fields requests : Fields) (a b : Option (List Term))
    (va : (Node.object fields a).Valid family) (vb : (Node.object requests b).Valid family)
    (left : ∀ x ∈ fields.map Prod.snd, Supported family x)
    (right : ∀ y ∈ requests.map Prod.snd, Supported family y) :
    «check/2» (dispatch fuel) (Node.object fields a).encode (Node.object requests b).encode =
      .ok (result (some true)) ↔ ∀ e ∈ entries requests b, ∃ value,
        Term.mapLookup fields e.1 = some value ∧ matchesAt 10000 value e.2 = some true := by
  rw [check_nodes fuel enough (.object fields a) (.object requests b) rfl va vb left right, compareNode]
  rw [success, every_success]
  apply forall_congr'
  intro e
  unfold lookup
  cases Term.mapLookup fields e.1 with
  | none =>
    have miss : matchesAt 10000 missing e.2 = some false := rfl
    simp [miss]
  | some x => simp

end Elixir.BeamJQ.ContainmentLawsTest
