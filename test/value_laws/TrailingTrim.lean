module

public import LeadingTrim

@[expose] public section

namespace Elixir.BeamJQ.ValueLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Value
open Erlang.erlang

-- A boundary just after the last non-whitespace scalar, or none for an all-whitespace input.
def trailingBoundary : List Nat → Option Nat
  | [] => none
  | value :: rest =>
    match trailingBoundary rest with
    | some boundary => some (boundary + 1)
    | none => if jqWhitespace value then none else some 1

theorem trailing_boundary_identifies_final_run (values : List Nat) :
    (values.drop ((trailingBoundary values).getD 0)).all jqWhitespace = true ∧
      match trailingBoundary values with
      | none => True
      | some index => ∃ value, values[index - 1]? = some value ∧ jqWhitespace value = false := by
  induction values with
  | nil => simp [trailingBoundary]
  | cons value rest ih =>
    cases boundary : trailingBoundary rest with
    | none =>
      have allWhite : rest.all jqWhitespace = true := by simpa [boundary] using ih.1
      cases white : jqWhitespace value <;> simp [trailingBoundary, boundary, white, allWhite]
    | some index =>
      have positive : index ≠ 0 := by
        cases rest with
        | nil => simp [trailingBoundary] at boundary
        | cons head tail =>
          cases suffix : trailingBoundary tail <;>
            simp [trailingBoundary, suffix] at boundary <;> omega
      simp [trailingBoundary, boundary] at ih ⊢
      obtain ⟨allWhite, last, observed, nonWhite⟩ := ih
      have step : index = (index - 1) + 1 := by omega
      refine ⟨?_, last, ?_, nonWhite⟩
      · simpa [List.drop_succ_cons] using allWhite
      · rw [step]
        simpa using observed

private theorem byte_aligned_term (bits : List Bool) (aligned : bits.length % 8 = 0) :
    ofBits bits = .bitstring (pack bits) 0 (valid_aligned _) := by
  unfold ofBits
  have last : (⟨bits.length % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 := Fin.ext aligned
  congr 1

private theorem alignment_append {left right : List Bool}
    (l : left.length % 8 = 0) (r : right.length % 8 = 0) :
    (left ++ right).length % 8 = 0 := by
  simp [List.length_append, Nat.add_mod, l, r]

private theorem trailing_scan {values : List Nat} {bits : List Bool} (encoding : Utf8Sequence values bits) :
    ∃ kept suffix, bits = kept ++ suffix ∧ kept.length % 8 = 0 ∧
      Utf8Sequence (values.drop ((trailingBoundary values).getD 0)) suffix ∧
      (trailingBoundary values = none → kept = []) ∧
      ∀ candidate, «trailing_whitespace/2» (ofBits bits) candidate =
        .ok (if trailingBoundary values = none then candidate else ofBits suffix) := by
  induction encoding with
  | empty =>
    refine ⟨[], [], rfl, rfl, .empty, fun _ => rfl, ?_⟩
    intro candidate
    rw [«trailing_whitespace/2».eq_def]
    have noByte : matchInteger (ofBits []) (.integer 8) 1 false false = none := by
      unfold matchInteger ofBits
      simp [toBits_length_aligned]
    simp [empty_utf8, extract, noByte, matchEnd_bits, trailingBoundary]
  | @cons value values character rest encoded aligned matched tail ih =>
    obtain ⟨kept, suffix, splitBits, keptAligned, suffixValid, keepEmpty, scan⟩ := ih
    have step (candidate : Term) :
        «trailing_whitespace/2» (ofBits (character ++ rest)) candidate =
          «trailing_whitespace/2» (ofBits rest) (if jqWhitespace value then candidate else ofBits rest) := by
      rw [«trailing_whitespace/2».eq_def]
      cases white : jqWhitespace value <;>
        simp [matched, extract, match_binary_tail tail, whitespace_matches_jq, white,
          Term.false, Term.true]
    cases boundary : trailingBoundary values with
    | none =>
      cases white : jqWhitespace value with
      | false =>
        refine ⟨character, rest, rfl, aligned, ?_, ?_, ?_⟩
        · simpa [trailingBoundary, boundary, white] using tail
        · simp [trailingBoundary, boundary, white]
        · intro candidate
          rw [step, scan]
          simp [trailingBoundary, boundary, white]
      | true =>
        refine ⟨[], character ++ rest, rfl, rfl, ?_, fun _ => rfl, ?_⟩
        · simpa [trailingBoundary, boundary, white] using Utf8Sequence.cons encoded aligned matched tail
        · intro candidate
          rw [step, scan]
          simp [trailingBoundary, boundary, white]
    | some index =>
      refine ⟨character ++ kept, suffix, ?_, alignment_append aligned keptAligned, ?_, ?_, ?_⟩
      · rw [List.append_assoc, ← splitBits]
      · simpa [trailingBoundary, boundary, List.drop_succ_cons] using suffixValid
      · simp [trailingBoundary, boundary]
      · intro candidate
        rw [step, scan]
        simp [trailingBoundary, boundary]

private theorem pack_append_aligned {left right : List Bool}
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

private theorem trim_right_at_boundary {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) :
    ∃ kept suffix, bits = kept ++ suffix ∧ kept.length % 8 = 0 ∧
      Utf8Sequence (values.drop ((trailingBoundary values).getD 0)) suffix ∧
      «trim_right/1» (ofBits bits) = .ok (ofBits kept) := by
  obtain ⟨kept, suffix, splitBits, keptAligned, suffixValid, keepEmpty, scan⟩ := trailing_scan encoding
  refine ⟨kept, suffix, splitBits, keptAligned, suffixValid, ?_⟩
  have observed : «trailing_whitespace/2» (ofBits bits) (ofBits bits) = .ok (ofBits suffix) := by
    rw [scan]
    split
    · rename_i allWhite
      rw [keepEmpty allWhite] at splitBits
      rw [splitBits]
      rfl
    · rfl
  unfold «trim_right/1»
  rw [observed, Lynx.Except.ok_bind]
  rw [splitBits, byte_aligned_term _ (alignment_append keptAligned (utf8_sequence_aligned suffixValid)),
    byte_aligned_term suffix (utf8_sequence_aligned suffixValid), byte_aligned_term kept keptAligned,
    pack_append_aligned keptAligned (utf8_sequence_aligned suffixValid)]
  have difference : ((pack kept ++ pack suffix).size : Int) - (pack suffix).size = (pack kept).size := by
    simp [ByteArray.size_append]
  have nonnegative : ¬ ((pack kept).size : Int) < 0 := by omega
  have within : ((pack kept).size : Int) ≤ (pack kept ++ pack suffix).size := by
    rw [ByteArray.size_append]
    omega
  simp only [«byte_size/1», Lynx.Except.ok_bind, «-/2_integers», difference, «binary_part/3»,
    nonnegative, ↓reduceIte, Int.zero_add, Int.le_refl, Int.natCast_nonneg, within,
    and_self, Int.toNat_natCast, Int.toNat_zero, ByteArray.extract_append_eq_left rfl]

theorem rtrim_drops_trailing_whitespace {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) :
    ∃ kept suffix, bits = kept ++ suffix ∧ kept.length % 8 = 0 ∧
      Utf8Sequence (values.drop ((trailingBoundary values).getD 0)) suffix ∧
      «trim/2» (.atom "right") (ofBits bits) = .ok (trimResult (ofBits kept)) := by
  obtain ⟨kept, suffix, splitBits, keptAligned, removed, trimmed⟩ := trim_right_at_boundary encoding
  refine ⟨kept, suffix, splitBits, keptAligned, removed, ?_⟩
  rw [utf8_sequence_binary encoding]
  unfold «trim/2»
  change («trim_right/1» (.bitstring (pack bits) 0 (valid_aligned _)) >>= _) = _
  rw [← utf8_sequence_binary encoding, trimmed]
  rfl

theorem trim_drops_whitespace_at_both_ends {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) :
    ∃ afterLeading kept suffix,
      Utf8Sequence (values.dropWhile jqWhitespace) afterLeading ∧
      afterLeading = kept ++ suffix ∧ kept.length % 8 = 0 ∧
      Utf8Sequence ((values.dropWhile jqWhitespace).drop
        ((trailingBoundary (values.dropWhile jqWhitespace)).getD 0)) suffix ∧
      «trim/2» (.atom "both") (ofBits bits) = .ok (trimResult (ofBits kept)) := by
  obtain ⟨afterLeading, leading, valid⟩ := leading_trim_sequence encoding
  obtain ⟨kept, suffix, splitBits, keptAligned, removed, trimmed⟩ := trim_right_at_boundary valid
  refine ⟨afterLeading, kept, suffix, valid, splitBits, keptAligned, removed, ?_⟩
  rw [utf8_sequence_binary encoding]
  unfold «trim/2»
  change («trim_left/1» (.bitstring (pack bits) 0 (valid_aligned _)) >>= _) = _
  rw [← utf8_sequence_binary encoding, leading, Lynx.Except.ok_bind, trimmed]
  rfl

theorem trailing_trim_law : «rtrim_and_trim_preserve_the_empty_binary:ensures/0» = .ok Term.true := by
  obtain ⟨r, s, rs, _, _, right⟩ := rtrim_drops_trailing_whitespace Utf8Sequence.empty
  have emptyRight : r = [] := by
    simpa using (List.append_eq_nil_iff.mp rs.symm).1
  obtain ⟨b, p, t, before, pt, _, _, both⟩ := trim_drops_whitespace_at_both_ends Utf8Sequence.empty
  cases before
  have emptyBoth : p = [] := (List.append_eq_nil_iff.mp pt.symm).1
  rw [emptyRight, empty_binary] at right
  rw [emptyBoth, empty_binary] at both
  unfold «rtrim_and_trim_preserve_the_empty_binary:ensures/0»
  rw [right, Lynx.Except.ok_bind, both, Lynx.Except.ok_bind]
  simp [trimResult, «=:=/2»]

end Elixir.BeamJQ.ValueLawsTest
