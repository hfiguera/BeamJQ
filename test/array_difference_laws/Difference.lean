module

public import Pairwise

@[expose] public section

namespace Elixir.BeamJQ.ArrayDifferenceLawsTest

open Lynx (Term)
open Elixir.BeamJQ.ArrayDifference

def result (items : List Term) : Term :=
  .tuple #[.atom "ok", .tuple #[.atom "array", .list items]]

-- The output is a stable filter of the entire left list. This also covers
-- empty and singleton sides, which bypass both indexed optimizations.
theorem difference (depth : Nat) (xs ys : List Term) (left : AllDirect xs) (right : AllDirect ys) :
    «run/2» (dispatch (depth + 1)) (.list xs) (.list ys) =
      .ok (result (xs.filter (fun x => !excluded ys x))) := by
  have scan := pairwise depth xs ys left right
  have fast := indexed xs ys left right
  unfold «run/2»
  match xs, ys with
  | _ :: _ :: _, _ :: _ :: _ =>
    simp only [Term.list] at fast ⊢
    rw [fast, Lynx.Except.ok_bind]
    rfl
  | [], _ | [_], _ | _ :: _ :: _, [] | _ :: _ :: _, [_] =>
    simp only [Term.list] at scan ⊢
    simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, scan]
    rfl

private theorem canonical {x : Term} (valid : Direct x) : Term.Canonical x := by
  cases valid <;> constructor

theorem excluded_iff {x : Term} {ys : List Term} (valid : Direct x) (right : AllDirect ys) :
    excluded ys x = true ↔ x ∈ ys := by
  unfold excluded
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, equal⟩
    have same := Term.eq_of_canonical (canonical valid) (canonical (right y hy))
      ((Term.equalExact_iff _ _ _).mp equal)
    exact same.symm ▸ hy
  · intro hx
    exact ⟨x, hx, by simp⟩

-- The right list may change order, multiplicity or even which execution
-- path runs. Only membership matters.
theorem same_exclusions (depth : Nat) (xs ys zs : List Term)
    (left : AllDirect xs) (right : AllDirect ys) (other : AllDirect zs)
    (same : ∀ x ∈ xs, x ∈ ys ↔ x ∈ zs) :
    «run/2» (dispatch (depth + 1)) (.list xs) (.list ys) =
      «run/2» (dispatch (depth + 1)) (.list xs) (.list zs) := by
  rw [difference depth xs ys left right, difference depth xs zs left other]
  have filters : xs.filter (fun x => !excluded ys x) = xs.filter (fun x => !excluded zs x) := by
    apply List.filter_congr
    intro x hx
    have eq := (excluded_iff (left x hx) right).trans
      ((same x hx).trans (excluded_iff (left x hx) other).symm)
    rw [Bool.eq_iff_iff.mpr eq]
  rw [filters]

end Elixir.BeamJQ.ArrayDifferenceLawsTest
