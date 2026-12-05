module

public import Elixir.BeamJQ.Value

@[expose] public section

namespace Elixir.BeamJQ.ValueLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Value
open Erlang.erlang

def scalar (value : Nat) : Prop :=
  value ≤ 0x10ffff ∧ (value < 0xd800 ∨ 0xdfff < value)

-- Record the standard encoding of each Unicode scalar and the decoder step
-- that leaves exactly the remaining encoding of the sequence.
inductive Utf8Sequence : List Nat → List Bool → Prop
  | empty : Utf8Sequence [] []
  | cons {value : Nat} {values : List Nat} {character rest : List Bool}
      (encoded : utf8Segment (.integer value) = .ok (ofBits character))
      (aligned : character.length % 8 = 0)
      (matched : matchUtf8 (ofBits (character ++ rest)) = some (.integer value, ofBits rest))
      (suffix : Utf8Sequence values rest) :
      Utf8Sequence (value :: values) (character ++ rest)

theorem utf8_sequence_exists (values : List Nat) (valid : ∀ n ∈ values, scalar n) :
    ∃ bits, Utf8Sequence values bits := by
  induction values with
  | nil => exact ⟨[], .empty⟩
  | cons value rest ih =>
    obtain ⟨tailBits, suffix⟩ := ih (fun n member => valid n (List.mem_cons_of_mem _ member))
    obtain ⟨bounded, unicode⟩ := valid value List.mem_cons_self
    obtain ⟨character, encoded, aligned, matched⟩ := matchUtf8_construct value tailBits bounded unicode
    exact ⟨character ++ tailBits, .cons encoded aligned matched suffix⟩

theorem utf8_sequence_aligned {values : List Nat} {bits : List Bool} (encoding : Utf8Sequence values bits) :
    bits.length % 8 = 0 := by
  induction encoding with
  | empty => rfl
  | cons _ aligned _ _ ih => simp [List.length_append, Nat.add_mod, aligned, ih]

theorem empty_binary : ofBits [] = .bitstring ⟨#[]⟩ 0 (valid_aligned _) := by
  have same := ofBits_toBits_aligned (⟨#[]⟩ : ByteArray)
  exact same

theorem empty_utf8 : matchUtf8 (ofBits []) = none := by
  unfold matchUtf8 ofBits
  simp only [pack_toBits]
  rfl

theorem byte_aligned_term (bits : List Bool) (aligned : bits.length % 8 = 0) :
    ofBits bits = .bitstring (pack bits) 0 (valid_aligned _) := by
  unfold ofBits
  have last : (⟨bits.length % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 := Fin.ext aligned
  congr 1

theorem alignment_append {left right : List Bool}
    (l : left.length % 8 = 0) (r : right.length % 8 = 0) :
    (left ++ right).length % 8 = 0 := by
  simp [List.length_append, Nat.add_mod, l, r]

theorem pack_append_aligned {left right : List Bool}
    (l : left.length % 8 = 0) (r : right.length % 8 = 0) :
    pack (left ++ right) = pack left ++ pack right := by
  let lbytes := pack left
  let rbytes := pack right
  have joined := append_bits left right
  rw [byte_aligned_term left l, byte_aligned_term right r,
    byte_aligned_term _ (alignment_append l r)] at joined
  have byteJoined :
      append (.bitstring lbytes 0 (valid_aligned _)) (.bitstring rbytes 0 (valid_aligned _)) =
        .ok (.bitstring (lbytes ++ rbytes) 0 (valid_aligned _)) := by
    rcases lbytes with ⟨⟨ls⟩⟩
    rcases rbytes with ⟨⟨rs⟩⟩
    exact append_bytes ls rs
  change append (.bitstring lbytes 0 (valid_aligned _)) (.bitstring rbytes 0 (valid_aligned _)) = _ at joined
  rw [byteJoined] at joined
  exact (Term.bitstring.inj (Except.ok.inj joined)).1.symm

theorem utf8_sequence_binary {values : List Nat} {bits : List Bool} (encoding : Utf8Sequence values bits) :
    ofBits bits = .bitstring (pack bits) 0 (valid_aligned _) :=
  byte_aligned_term bits (utf8_sequence_aligned encoding)

theorem match_binary_tail {values : List Nat} {bits : List Bool} (encoding : Utf8Sequence values bits) :
    matchTail (ofBits bits) (.atom "all") 8 = true := by
  change (bitSize (pack bits) _ % 8 == 0) = true
  rw [pack_bitSize, utf8_sequence_aligned encoding]
  rfl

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

end Elixir.BeamJQ.ValueLawsTest
