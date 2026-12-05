module

public import Length
public import LeadingTrim

@[expose] public section

namespace Elixir.BeamJQ.ValueLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Value
open Erlang.erlang

-- Each chunk is the standard encoding of its corresponding Unicode scalar.
inductive Utf8Chunks : List Nat → List Bool → Prop
  | empty : Utf8Chunks [] []
  | cons {value : Nat} {values : List Nat} {character rest : List Bool}
      (encoded : utf8Segment (.integer value) = .ok (ofBits character))
      (suffix : Utf8Chunks values rest) : Utf8Chunks (value :: values) (character ++ rest)

private theorem drop_scalars {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) (n : Nat) (bound : n ≤ values.length) :
    ∃ leading suffix, bits = leading ++ suffix ∧ leading.length % 8 = 0 ∧
      Utf8Chunks (values.take n) leading ∧ Utf8Sequence (values.drop n) suffix ∧
      «drop_codepoints/2» (ofBits bits) (.integer n) = .ok (ofBits suffix) := by
  induction encoding generalizing n with
  | empty =>
    have zero : n = 0 := Nat.eq_zero_of_le_zero bound
    subst n
    exact ⟨[], [], rfl, rfl, .empty, .empty, by rw [«drop_codepoints/2».eq_def]; rfl⟩
  | @cons value values character rest encoded aligned matched tail ih =>
    cases n with
    | zero =>
      exact ⟨[], character ++ rest, rfl, rfl, .empty, .cons encoded aligned matched tail,
        by rw [«drop_codepoints/2».eq_def]; rfl⟩
    | succ n =>
      obtain ⟨leading, suffix, splitBits, prefixAligned, chunked, remaining, skipped⟩ :=
        ih n (Nat.le_of_succ_le_succ bound)
      refine ⟨character ++ leading, suffix, ?_, alignment_append aligned prefixAligned,
        .cons encoded chunked, remaining, ?_⟩
      · rw [List.append_assoc, ← splitBits]
      · rw [«drop_codepoints/2».eq_def]
        simp [matched, extract, match_binary_tail tail, «-/2_integers», Int.natCast_succ,
          skipped, show (n : Int) + 1 ≠ 0 by omega]

private theorem binary_prefix {leading suffix : List Bool}
    (p : leading.length % 8 = 0) (s : suffix.length % 8 = 0) :
    (do
      let total ← «byte_size/1» (ofBits (leading ++ suffix))
      let remaining ← «byte_size/1» (ofBits suffix)
      let count ← «-/2» total remaining
      «binary_part/3» (ofBits (leading ++ suffix)) (.integer 0) count) = .ok (ofBits leading) := by
  rw [byte_aligned_term _ (alignment_append p s), byte_aligned_term suffix s,
    byte_aligned_term leading p, pack_append_aligned p s]
  have difference : ((pack leading ++ pack suffix).size : Int) - (pack suffix).size =
      (pack leading).size := by simp [ByteArray.size_append]
  have nonnegative : ¬ ((pack leading).size : Int) < 0 := by omega
  have within : ((pack leading).size : Int) ≤ (pack leading ++ pack suffix).size := by
    rw [ByteArray.size_append]
    omega
  simp only [«byte_size/1», Lynx.Except.ok_bind, «-/2», difference,
    «binary_part/3», nonnegative, ↓reduceIte, Int.zero_add, Int.le_refl, Int.natCast_nonneg,
    within, and_self, Int.toNat_natCast, Int.toNat_zero, ByteArray.extract_append_eq_left rfl]

theorem utf8_slice_selects_scalar_span {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) (start stop : Nat)
    (ordered : start ≤ stop) (within : stop ≤ values.length) :
    «utf8_size/1» (ofBits bits) = .ok (.integer values.length) ∧
      ∃ leading middle suffix, bits = leading ++ middle ++ suffix ∧
        Utf8Chunks (values.take start) leading ∧
        Utf8Chunks ((values.drop start).take (stop - start)) middle ∧
        Utf8Sequence (values.drop stop) suffix ∧
        «utf8_slice/3» (ofBits bits) (.integer start) (.integer stop) = .ok (ofBits middle) := by
  obtain ⟨leading, selected, splitBits, _, prefixChunks, afterStart, skipped⟩ :=
    drop_scalars encoding start (Nat.le_trans ordered within)
  have restBound : stop - start ≤ (values.drop start).length := by
    rw [List.length_drop]
    omega
  obtain ⟨middle, suffix, splitSelected, middleAligned, middleChunks, afterStop, kept⟩ :=
    drop_scalars afterStart (stop - start) restBound
  have addition : start + (stop - start) = stop := by omega
  have suffixEncoding : Utf8Sequence (values.drop stop) suffix := by
    simpa [List.drop_drop, Nat.add_comm, addition] using afterStop
  refine ⟨?_, leading, middle, suffix, ?_, prefixChunks, middleChunks, suffixEncoding, ?_⟩
  · unfold «utf8_size/1»
    simpa using count_utf8_scalars encoding 0
  · rw [splitBits, splitSelected, List.append_assoc]
  · have difference : (stop : Int) - (start : Int) = ((stop - start : Nat) : Int) := by omega
    unfold «utf8_slice/3»
    simp only [skipped, «-/2», difference, kept, Lynx.Except.ok_bind]
    rw [splitSelected]
    exact binary_prefix middleAligned (utf8_sequence_aligned suffixEncoding)

theorem utf8_slice_example : «slices_complete_utf8_scalars:ensures/0» = .ok Term.true := by
  cbv

end Elixir.BeamJQ.ValueLawsTest
