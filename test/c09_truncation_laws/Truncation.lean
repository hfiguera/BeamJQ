module

public import Elixir.BeamJQ.Verification.C09DiagnosticLawsTest
public import Elixir.BeamJQ.RuntimeError
public import Utf8Encoding

@[expose] public section

namespace Elixir.BeamJQ.Verification.C09DiagnosticLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.RuntimeError Elixir.BeamJQ.ValueLawsTest Erlang.erlang

private theorem aligned_byte_size (bits : List Bool) (aligned : bits.length % 8 = 0) :
    «byte_size/1» (ofBits bits) = .ok (.integer (pack bits).size) := by
  rw [byte_aligned_term bits aligned]
  rfl

private theorem utf8_suffix_step {value : Nat} {values : List Nat} {character rest : List Bool}
    (aligned : character.length % 8 = 0)
    (matched : matchUtf8 (ofBits (character ++ rest)) = some (.integer value, ofBits rest))
    (suffix : Utf8Sequence values rest) (budget : Nat) :
    «utf8_suffix/2» (ofBits (character ++ rest)) (.integer budget) =
      if (pack character).size ≤ budget then
        «utf8_suffix/2» (ofBits rest) (.integer (budget - (pack character).size : Nat))
      else .ok (ofBits (character ++ rest)) := by
  have restAligned := utf8_sequence_aligned suffix
  have total := aligned_byte_size (character ++ rest) (alignment_append aligned restAligned)
  have remaining := aligned_byte_size rest restAligned
  have width : ((pack (character ++ rest)).size : Int) - (pack rest).size = (pack character).size := by
    rw [pack_append_aligned aligned restAligned, ByteArray.size_append]
    omega
  rw [«utf8_suffix/2».eq_def]
  simp only [matched, extract, match_binary_tail suffix, total, remaining, Lynx.Except.ok_bind,
    «-/2_integers», width, «=</2_integers», Int.ofNat_le]
  by_cases fits : (pack character).size ≤ budget
  · simp only [fits, ↓reduceIte, Term.true, Int.ofNat_sub fits]
  · simp only [fits, ↓reduceIte, Term.false, Lynx.Except.pure_eq_ok]

-- The next scalar, when present, would exceed the original byte budget.
def nextScalarExceeds (budget used : Nat) (tail : List Bool) : Prop :=
  ∀ (next : Int) (rest : List Bool),
    matchUtf8 (ofBits tail) = some (.integer next, ofBits rest) →
      budget < used + ((pack tail).size - (pack rest).size)

theorem utf8_suffix_finds_longest_prefix {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) (budget : Nat) :
    ∃ (count : Nat) (leading tail : List Bool),
      bits = leading ++ tail ∧ leading.length % 8 = 0 ∧
      Utf8Chunks (values.take count) leading ∧ Utf8Sequence (values.drop count) tail ∧
      (pack leading).size ≤ budget ∧ nextScalarExceeds budget (pack leading).size tail ∧
      «utf8_suffix/2» (ofBits bits) (.integer budget) = .ok (ofBits tail) := by
  induction encoding generalizing budget with
  | empty =>
    refine ⟨0, [], [], rfl, rfl, .empty, .empty, ?_, ?_, ?_⟩
    · exact Nat.zero_le _
    · intro next rest decoded
      rw [empty_utf8] at decoded
      cases decoded
    · rw [«utf8_suffix/2».eq_def]
      simp [empty_utf8, extract]
  | @cons value values character rest encoded aligned matched suffix ih =>
    let width := (pack character).size
    have alignedRest := utf8_sequence_aligned suffix
    have total : (pack (character ++ rest)).size = width + (pack rest).size := by
      rw [pack_append_aligned aligned alignedRest, ByteArray.size_append]
    by_cases fits : width ≤ budget
    · obtain ⟨count, leading, tail, decomposition, leadingAligned, chunks, remaining,
          room, maximal, restScan⟩ := ih (budget - width)
      have prefixSize : (pack (character ++ leading)).size = width + (pack leading).size := by
        rw [pack_append_aligned aligned leadingAligned, ByteArray.size_append]
      refine ⟨count + 1, character ++ leading, tail, ?_, alignment_append aligned leadingAligned,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.append_assoc, ← decomposition]
      · simpa only [List.take_succ_cons] using Utf8Chunks.cons encoded chunks
      · simpa only [List.drop_succ_cons] using remaining
      · rw [prefixSize]
        omega
      · intro next after decoded
        rw [prefixSize]
        have overflow := maximal next after decoded
        omega
      · have scan := utf8_suffix_step aligned matched suffix budget
        simpa only [show (pack character).size ≤ budget from fits, ↓reduceIte, width, restScan] using scan
    · refine ⟨0, [], character ++ rest, rfl, rfl, .empty, .cons encoded aligned matched suffix,
        ?_, ?_, ?_⟩
      · exact Nat.zero_le _
      · intro next after decoded
        have sameTail := (Prod.mk.inj (Option.some.inj (decoded.symm.trans matched))).2
        have sameBytes : pack after = pack rest := by
          unfold ofBits at sameTail
          exact (Term.bitstring.inj sameTail).1
        rw [sameBytes, total]
        omega
      · have scan := utf8_suffix_step aligned matched suffix budget
        simpa only [show ¬ (pack character).size ≤ budget from fits, ↓reduceIte] using scan

theorem utf8_prefix_keeps_longest_whole_scalar_prefix {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) (budget : Nat) :
    ∃ (count : Nat) (leading tail : List Bool),
      bits = leading ++ tail ∧ leading.length % 8 = 0 ∧ Utf8Chunks (values.take count) leading ∧
      Utf8Sequence (values.drop count) tail ∧ (pack leading).size ≤ budget ∧
      nextScalarExceeds budget (pack leading).size tail ∧
      «utf8_prefix/2» (ofBits bits) (.integer budget) = .ok (ofBits leading) := by
  obtain ⟨count, leading, tail, decomposition, leadingAligned, chunks, suffix, room, maximal, scan⟩ :=
    utf8_suffix_finds_longest_prefix encoding budget
  refine ⟨count, leading, tail, decomposition, leadingAligned, chunks, suffix, room, maximal, ?_⟩
  unfold «utf8_prefix/2»
  rw [scan, Lynx.Except.ok_bind, decomposition]
  exact binary_prefix leadingAligned (utf8_sequence_aligned suffix)

inductive PreviewDelimiter where
  | string
  | object
  | array

def PreviewDelimiter.openByte : PreviewDelimiter → UInt8
  | .string => 34
  | .object => 123
  | .array => 91

def PreviewDelimiter.closeByte : PreviewDelimiter → UInt8
  | .string => 34
  | .object => 125
  | .array => 93

def previewBytes (bytes : List UInt8) : Term :=
  .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

private theorem preview_byte_count (bytes : List UInt8) :
    «byte_size/1» (previewBytes bytes) = .ok (.integer bytes.length) := by
  simp [previewBytes, «byte_size/1», ByteArray.size]

private theorem preview_binary_tail (bytes : List UInt8) : matchTail (previewBytes bytes) (.atom "all") 8 = true := by
  simp [previewBytes, matchTail, bitSize]
  split <;> simp

private theorem delimited_preview_appends_trailer (encoded : Term) (leading trailer : List UInt8)
    (kept : «utf8_prefix/2» encoded (.integer 25) = .ok (previewBytes leading)) :
    «delimited_preview/2» encoded (previewBytes trailer) = .ok (previewBytes (leading ++ trailer)) := by
  have lead : binarySegment (previewBytes leading) (.atom "all") 8 = .ok (previewBytes leading) :=
    binarySegment_aligned _
  have finish : binarySegment (previewBytes trailer) (.atom "all") 8 = .ok (previewBytes trailer) :=
    binarySegment_aligned _
  unfold «delimited_preview/2»
  simp only [kept, lead, finish, Lynx.Except.ok_bind, Except.bind]
  exact append_bytes _ _

theorem long_delimited_preview_uses_utf8_prefix (delimiter : PreviewDelimiter)
    (rest leading : List UInt8) (long : 29 < rest.length + 1)
    (kept : «utf8_prefix/2» (previewBytes (delimiter.openByte :: rest)) (.integer 25) =
      .ok (previewBytes leading)) :
    «truncate/1» (previewBytes (delimiter.openByte :: rest)) =
      .ok (previewBytes (leading ++ [46, 46, 46, delimiter.closeByte])) := by
  have size := preview_byte_count (delimiter.openByte :: rest)
  have fits : ¬ ((delimiter.openByte :: rest).length : Int) ≤ 29 := by
    simp only [List.length_cons]
    omega
  have first : matchInteger (previewBytes (delimiter.openByte :: rest)) (.integer 8) 1 false false =
      some (.integer delimiter.openByte.toNat, previewBytes rest) :=
    matchInteger_byte _ _ _
  cases delimiter <;>
    simp only [PreviewDelimiter.openByte, PreviewDelimiter.closeByte] at size fits first kept ⊢
  all_goals
    unfold «truncate/1»
    simp only [size, Lynx.Except.ok_bind, «=</2_integers», fits, ↓reduceIte, Lynx.Except.tryWith_ok,
      Lynx.Except.pure_eq_ok, Lynx.Except.guard_ok, Term.false, first, extract, preview_binary_tail]
    exact delimited_preview_appends_trailer _ _ _ kept

theorem long_utf8_preview_keeps_maximal_prefix {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) (delimiter : PreviewDelimiter) (rest : List UInt8)
    (starts : ofBits bits = previewBytes (delimiter.openByte :: rest)) (long : 29 < rest.length + 1) :
    ∃ (count : Nat) (leading tail : List Bool),
      bits = leading ++ tail ∧ Utf8Chunks (values.take count) leading ∧
      Utf8Sequence (values.drop count) tail ∧ (pack leading).size ≤ 25 ∧
      nextScalarExceeds 25 (pack leading).size tail ∧
      «truncate/1» (ofBits bits) =
        .ok (previewBytes ((pack leading).data.toList ++ [46, 46, 46, delimiter.closeByte])) := by
  obtain ⟨count, leading, tail, decomposition, aligned, chunks, suffix, room, maximal, kept⟩ :=
    utf8_prefix_keeps_longest_whole_scalar_prefix encoding 25
  have asBytes : ofBits leading = previewBytes (pack leading).data.toList := by
    rw [byte_aligned_term leading aligned]
    simp [previewBytes]
  rw [starts, asBytes] at kept
  refine ⟨count, leading, tail, decomposition, chunks, suffix, room, maximal, ?_⟩
  rw [starts]
  exact long_delimited_preview_uses_utf8_prefix delimiter rest _ long kept

private theorem preview_bytes_of (value : Term) (binary : «is_binary/1» value = .ok Term.true) :
    ∃ (bytes : ByteArray) (valid : Valid bytes 0), value = .bitstring bytes 0 valid := by
  cases value <;> try (simp [«is_binary/1», Term.true, Term.false] at binary; done)
  case bitstring bytes bits valid =>
    obtain ⟨bits, bound⟩ := bits
    cases bits with
    | zero => exact ⟨bytes, valid, rfl⟩
    | succ count => simp [«is_binary/1», Term.true, Term.false] at binary

theorem short_previews_keep_every_byte_law (encoded : Term)
    (required : «short_previews_keep_every_byte:requires/1» encoded = .ok Term.true) :
    «short_previews_keep_every_byte:ensures/1» encoded = .ok Term.true := by
  unfold «short_previews_keep_every_byte:requires/1» at required
  obtain ⟨binary, short⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp required
  obtain ⟨bytes, valid, rfl⟩ := preview_bytes_of encoded binary
  have size : (bytes.size : Int) ≤ 29 := by
    simpa [«byte_size/1», «=</2_integers», Term.true, Term.false] using short
  unfold «short_previews_keep_every_byte:ensures/1»
  have unchanged : «truncate/1» (.bitstring bytes 0 valid) = .ok (.bitstring bytes 0 valid) := by
    unfold «truncate/1»
    simp [«byte_size/1», «=</2_integers», size, Term.true]
  rw [unchanged, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

end Elixir.BeamJQ.Verification.C09DiagnosticLawsTest
