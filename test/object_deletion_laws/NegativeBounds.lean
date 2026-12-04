module

public import SortedArrays
import all Lynx.Term.FiniteFloat

@[expose] public section

namespace Elixir.BeamJQ.ObjectDeletionLawsTest

open Lynx (Term Exception)
open Erlang.erlang
open Elixir.BeamJQ.Path
open Elixir.BeamJQ.ArrayDeletion

-- The sum is the Erlang binary64 result. The bound must be shifted before
-- clipping and rounding, including when that sum rounds to an integer.
theorem negative_clip (bound : Term.FiniteFloat) (size : Int) (shifted : Term)
    (negative : «</2» (.float bound) (.integer 0) = .ok Term.true)
    (sum : «+/2» (.integer size) (.float bound) = .ok shifted) :
    «clip_bound/2» (.float bound) (.integer size) =
      (do let low ← «max/2» shifted (.integer 0); «min/2» low (.integer size)) := by
  unfold «clip_bound/2» «position/2»
  simp [negative, sum, Term.true]

private theorem negative_bound_in_range (bound : Term.FiniteFloat) (shifted : Term.FiniteFloat) (default : Term)
    (negative : «</2» (.float bound) (.integer 0) = .ok Term.true)
    (sum : «+/2» (.integer 3) (.float bound) = .ok (.float shifted))
    (above : (Term.compare (Term.fuel (.float shifted) (.integer 0)) (.float shifted) (.integer 0)).isGE = true)
    (below : (Term.compare (Term.fuel (.float shifted) (.integer 3)) (.float shifted) (.integer 3)).isLE = true) :
    «slice_bound/3» (.float bound) (.integer 3) default = .ok (okValue (.float shifted)) := by
  unfold «slice_bound/3»
  simp [float_identity, «is_number/1», Term.true, negative_clip bound 3 (.float shifted) negative sum,
    «min/2», «max/2», above, below, okValue]

private theorem plain_sum {x : Term} {rounded : Term.FiniteFloat}
    (checked : (do let total ← «+/2» (.integer 3) x; «=:=/2» total (.float rounded)) = .ok Term.true) :
    «+/2» (.integer 3) x = .ok (.float rounded) := by
  obtain ⟨value, added, same⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp checked
  have identifies : value = .float rounded := by
    simpa [«=:=/2», Term.equalExact_eq_decide, Term.true, Term.false] using same
  simpa only [identifies] using added

theorem negative_fractional_slice_law (first second third start stop : Term)
    (required : «negative_fractional_slice_traversal:requires/5» first second third start stop = .ok Term.true) :
    «negative_fractional_slice_traversal:ensures/5» first second third start stop = .ok Term.true := by
  unfold «negative_fractional_slice_traversal:requires/5» at required
  simp only [Term.true, Lynx.Except.andAlso_eq_true] at required
  obtain ⟨⟨⟨⟨⟨firstIs, lastIs⟩, firstNeg⟩, lastNeg⟩, firstAdded⟩, lastAdded⟩ := required
  cases start <;> simp [«is_float/1»] at firstIs
  cases stop <;> simp [«is_float/1»] at lastIs
  rename_i start stop
  have firstShift := plain_sum (rounded := ⟨false, 1022, 0⟩) firstAdded
  have lastShift := plain_sum (rounded := ⟨false, 1023, 2251799813685248⟩) lastAdded
  have startResolves : «slice_bound/3» (.float start) (.integer 3) (.integer 0) =
      .ok (okValue lowerFraction) := by
    apply negative_bound_in_range _ _ _ firstNeg firstShift
    · rw [Term.compare_step]; decide +kernel
    · rw [Term.compare_step]; decide +kernel
  have stopResolves : «slice_bound/3» (.float stop) (.integer 3) (.integer 3) =
      .ok (okValue upperFraction) := by
    apply negative_bound_in_range _ _ _ lastNeg lastShift
    · rw [Term.compare_step]; decide +kernel
    · rw [Term.compare_step]; decide +kernel
  have deleted := delete_resolved_fractional first second third (.float start) (.float stop)
    (resolves_fractional_range startResolves stopResolves)
  unfold «negative_fractional_slice_traversal:ensures/5»
  change (do
    let key ← «slice_key/2» (.float start) (.float stop)
    let actual ← «delete_sorted/2» (arrayList [first, second, third]) (Term.list [Term.list [key, .integer 1]])
    «=:=/2» actual (success (arrayList [first, third]) true)) = .ok Term.true
  rw [slice_key_resolves, Lynx.Except.ok_bind, deleted, Lynx.Except.ok_bind]
  simp [success, arrayList, array, flag, «=:=/2»]

private theorem shifted_lower :
    (⟨false, 1024, 2251799813685248⟩ : Term.FiniteFloat).add ⟨true, 1024, 1125899906842624⟩ =
      some ⟨false, 1022, 0⟩ := by
  unfold Term.FiniteFloat.add
  decide +kernel

private theorem shifted_upper :
    (⟨false, 1024, 2251799813685248⟩ : Term.FiniteFloat).add ⟨true, 1023, 2251799813685248⟩ =
      some ⟨false, 1023, 2251799813685248⟩ := by
  unfold Term.FiniteFloat.add
  decide +kernel

theorem verified_negative_fixture (first second third : Term) :
    «negative_fractional_fixture:ensures/3» first second third = .ok Term.true := by
  let start : Term.FiniteFloat := ⟨true, 1024, 1125899906842624⟩
  let stop : Term.FiniteFloat := ⟨true, 1023, 2251799813685248⟩
  have three : Term.FiniteFloat.ofInt 3 = some ⟨false, 1024, 2251799813685248⟩ := by decide +kernel
  have startNegative : «</2» (.float start) (.integer 0) = .ok Term.true := by
    have order : Term.compare (Term.fuel (.float start) (.integer 0)) (.float start) (.integer 0) = .lt := by
      rw [Term.compare_step]; decide +kernel
    simp [«</2», order]
  have stopNegative : «</2» (.float stop) (.integer 0) = .ok Term.true := by
    have order : Term.compare (Term.fuel (.float stop) (.integer 0)) (.float stop) (.integer 0) = .lt := by
      rw [Term.compare_step]; decide +kernel
    simp [«</2», order]
  have startAdded : «+/2» (.integer 3) (.float start) = .ok lowerFraction := by
    simp [«+/2», three, start, shifted_lower, lowerFraction]
  have stopAdded : «+/2» (.integer 3) (.float stop) = .ok upperFraction := by
    simp [«+/2», three, stop, shifted_upper, upperFraction]
  have admitted : «negative_fractional_slice_traversal:requires/5» first second third (.float start) (.float stop) =
      .ok Term.true := by
    unfold «negative_fractional_slice_traversal:requires/5»
    simp [startNegative, stopNegative, startAdded, stopAdded, «is_float/1», lowerFraction, upperFraction,
      «=:=/2», Term.true]
  exact negative_fractional_slice_law first second third (.float start) (.float stop) admitted

end Elixir.BeamJQ.ObjectDeletionLawsTest
