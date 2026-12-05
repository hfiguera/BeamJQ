module

public import Elixir.BeamJQ.Value
public import Utf8Encoding

@[expose] public section

namespace Elixir.BeamJQ.ValueLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Value
open Erlang.erlang

theorem count_utf8_scalars {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) (count : Int) :
    «codepoints/2» (ofBits bits) (.integer count) = .ok (.integer (count + values.length)) := by
  induction encoding generalizing count with
  | empty =>
    rw [«codepoints/2»]
    simp [matchEnd_bits]
  | @cons value values character rest _ _ matched suffix ih =>
    have nonempty : character ++ rest ≠ [] := by
      intro empty
      rw [empty, empty_utf8] at matched
      contradiction
    have continuing : matchEnd (ofBits (character ++ rest)) = false := by
      rw [matchEnd_bits]
      exact Bool.eq_false_iff.mpr (fun same => nonempty (List.eq_nil_of_length_eq_zero (beq_iff_eq.mp same)))
    have tailAligned : matchTail (ofBits rest) (.atom "all") 8 = true := by
      simp only [matchTail, ofBits, pack_bitSize]
      simp [utf8_sequence_aligned suffix]
    rw [«codepoints/2»]
    simp [continuing, matched, extract, tailAligned, «+/2_integers», ih, Int.natCast_succ] <;> omega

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

end Elixir.BeamJQ.ValueLawsTest
