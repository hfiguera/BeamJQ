module

public import FiniteBounds
public import Utf8Slice

@[expose] public section

namespace Elixir.BeamJQ.Verification.N05LawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Path
open Elixir.BeamJQ.ValueLawsTest

theorem string_access_uses_normalized_span {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) (first last : Term) (start stop : Nat)
    (ordered : start ≤ stop) (within : stop ≤ values.length)
    (normalized : «slice_range/2» (.integer values.length) (sliceKey first last) =
      .ok (rangeResult start stop)) :
    ∃ selected, Utf8Chunks ((values.drop start).take (stop - start)) selected ∧
      «access/2» (ofBits bits) (sliceKey first last) = .ok (boundResult (ofBits selected)) := by
  obtain ⟨counted, _, selected, _, _, _, chunks, _, extraction⟩ :=
    utf8_slice_selects_scalar_span encoding start stop ordered within
  have recognized : ∃ entries, sliceKey first last = .map entries := ⟨_, rfl⟩
  have access :
      «access/2» (ofBits bits) (sliceKey first last) =
        «string_slice/2» (ofBits bits) (sliceKey first last) := by
    obtain ⟨entries, key⟩ := recognized
    rw [key, utf8_sequence_binary encoding]
    conv => lhs; unfold «access/2»
    rfl
  refine ⟨selected, chunks, ?_⟩
  have measured : «string_size/1» (ofBits bits) = .ok (.integer values.length) := by
    unfold «string_size/1»
    rw [counted]
    rfl
  rw [access]
  simp only [«string_slice/2», measured, normalized, rangeResult, extraction,
    Lynx.Except.ok_bind, boundResult]
  rfl

theorem string_access_preserves_exact_finite_scalar_span {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits)
    (first last shiftedFirst shiftedLast : Term.FiniteFloat)
    (firstPosition : relativeFloat values.length first = some shiftedFirst)
    (lastPosition : relativeFloat values.length last = some shiftedLast) :
    let start := (startSlot values.length shiftedFirst).toNat
    let stop := (stopSlot values.length shiftedFirst shiftedLast).toNat
    ∃ selected, Utf8Chunks ((values.drop start).take (stop - start)) selected ∧
      «access/2» (ofBits bits) (sliceKey (wrapped (.float first)) (wrapped (.float last))) =
        .ok (boundResult (ofBits selected)) := by
  have nonnegative : (0 : Int) ≤ values.length := by omega
  obtain ⟨lower, ordered, within⟩ := normalized_slots_in_bounds values.length shiftedFirst shiftedLast nonnegative
  have normalized := finite_range values.length first last shiftedFirst shiftedLast nonnegative
    firstPosition lastPosition
  apply string_access_uses_normalized_span encoding
  · omega
  · omega
  · simpa [Int.toNat_of_nonneg lower, Int.toNat_of_nonneg (Int.le_trans lower ordered)] using normalized

end Elixir.BeamJQ.Verification.N05LawsTest
