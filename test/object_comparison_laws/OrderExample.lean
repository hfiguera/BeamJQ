module

public import Deep

@[expose] public section

namespace Elixir.BeamJQ.ObjectComparisonLawsTest

open Lynx (Term)
open Elixir.BeamJQ.IEEEPathOrderLawsTest (integerOrder)
open Elixir.BeamJQ.Comparison
open Erlang.erlang

private def key : ByteArray := ⟨#[107]⟩
private def sample (tag : Bool) (a : Int) : Tree Int :=
  .array tag [.obj none [(key, .array (!tag) [.number a])]]

private theorem single (f : Child α) (x y : Tree α) :
    scan f [x] [y] = f x y := by
  rw [scan]
  split
  · rename_i h; rw [h]; rfl
  · rfl

private theorem result (a b : Int) :
    reference integerOrder 10001 (sample false a) (sample true b) = orderAtom (compare a b) := by
  have ks (x : Tree Int) : names integerOrder [(key, x)] = [key] := by
    simp only [names, rawNames, fields, List.map_cons, List.map_nil, Term.mapEntries_singleton]; rfl
  have self : binaryKeyOrder key key = .eq := Term.compare_self _
  unfold sample
  rw [reference, layer, single, reference, layer, ks, ks, byKeys, ite_eq_right (by decide),
    ite_eq_right (by decide), keyListOrder, self]
  simp only [keyListOrder, ↓reduceIte, members, List.map_cons, List.map_nil, field, single]
  rw [reference, layer, single, reference, layer]
  rfl

theorem nested_field_law (x y : Term)
    (required : «nested_field_order:requires/2» x y = .ok Term.true) :
    «nested_field_order:ensures/2» x y = .ok Term.true := by
  have int (t : Term) (ok : «is_integer/1» t = .ok Term.true) : ∃ i, t = .integer i := by
    cases t <;> simp [«is_integer/1», Term.true, Term.false] at ok
    exact ⟨_, rfl⟩
  simp only [«nested_field_order:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at required
  obtain ⟨a, rfl⟩ := int x required.1
  obtain ⟨b, rfl⟩ := int y required.2
  have h := bounded_order integerOrder (sample false a) (sample true b)
  rw [result] at h
  simp [sample, Tree.encode, integerOrder, object, binaryKey, key] at h
  simp only [«nested_field_order:ensures/2», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  rw [h, Lynx.Except.ok_bind]
  rcases (show a < b ∨ a = b ∨ b < a by omega) with lt | rfl | gt
  · rw [Int.compare_eq_lt.mpr lt]; simp [«</2_integers», lt]; rfl
  · simp [«</2_integers», «>/2_integers», orderAtom, eqOrder, Term.false]
  · rw [Int.compare_eq_gt.mpr gt]; simp [«</2_integers», «>/2_integers», show ¬a < b by omega, gt]; rfl

end Elixir.BeamJQ.ObjectComparisonLawsTest
