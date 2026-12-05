module

public import Implode

@[expose] public section

namespace Elixir.BeamJQ.ValueLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Value
open Erlang.erlang

theorem integer_unicode_scalar_passes_through (code : Nat) (unicode : scalar code) :
    «codepoint/1» (number (.integer code)) = .ok (.integer code) := by
  have lower : 0 ≤ (code : Int) := by omega
  have upper : (code : Int) ≤ 0x10ffff := Int.ofNat_le.mpr unicode.1
  rcases unicode.2 with before | after
  · have outside : ¬ (55296 : Int) ≤ code := by omega
    simp [«codepoint/1», number, «is_integer/1», lower, upper, outside, Term.true, Term.false]
  · have outside : (57343 : Int) < code := by omega
    have above : (55296 : Int) ≤ code := by omega
    simp [«codepoint/1», number, «is_integer/1», lower, upper, outside, above, Term.true]

private theorem decoded_values_are_scalar_inputs (codes : List Nat) (valid : ∀ code ∈ codes, scalar code) :
    ScalarInputs (codes.map fun (code : Nat) => number (.integer code)) codes := by
  induction codes with
  | nil => exact .nil
  | cons code rest ih =>
    exact .cons (integer_unicode_scalar_passes_through code (valid code List.mem_cons_self))
      (ih fun code member => valid code (List.mem_cons_of_mem _ member))

theorem implode_reconstructs_decoded_utf8 {codes : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence codes bits) (valid : ∀ code ∈ codes, scalar code) :
    «implode/1» (.tuple #[.atom "array", codepointTerms codes]) = .ok (imploded (ofBits bits)) := by
  obtain ⟨chunks, produced, chunkBits⟩ := utf8_sequence_has_chunks encoding
  exact implode_joins_a_successful_chunk_result _ _ _
    (returns_ordered_chunks (decoded_values_are_scalar_inputs codes valid) produced)
    (iodata_joins_ordered_utf8_chunks chunkBits)

theorem explode_and_implode_round_trip_utf8 {codes : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence codes bits) (valid : ∀ code ∈ codes, scalar code) :
    «explode/1» (ofBits bits) = .ok (explodeResult codes) ∧
      «implode/1» (.tuple #[.atom "array", codepointTerms codes]) = .ok (imploded (ofBits bits)) :=
  ⟨explode_decodes_sequence encoding, implode_reconstructs_decoded_utf8 encoding valid⟩

theorem implode_explode_scalar_law (codepoint : Term)
    (required : «implode_reverses_explode_for_a_utf8_scalar:requires/1» codepoint = .ok Term.true) :
    «implode_reverses_explode_for_a_utf8_scalar:ensures/1» codepoint = .ok Term.true := by
  have scalarGuard : «explode_decodes_a_utf8_scalar:requires/1» codepoint = .ok Term.true := required
  obtain ⟨code, rfl, inRange, unicode⟩ := scalar_from_explode_requirements codepoint scalarGuard
  obtain ⟨bits, encoded, aligned, matched⟩ := matchUtf8_construct code [] inRange unicode
  have sequence : Utf8Sequence [code] bits := by
    simpa only [List.append_nil] using Utf8Sequence.cons encoded aligned matched Utf8Sequence.empty
  have valid : ∀ value ∈ [code], scalar value := by
    intro value member
    rw [List.mem_singleton.mp member]
    exact ⟨inRange, unicode⟩
  obtain ⟨decoded, joined⟩ := explode_and_implode_round_trip_utf8 sequence valid
  unfold «implode_reverses_explode_for_a_utf8_scalar:ensures/1»
  rw [encoded, Lynx.Except.ok_bind, decoded, Lynx.Except.ok_bind]
  change («implode/1» (.tuple #[.atom "array", codepointTerms [code]]) >>= _) = _
  rw [joined, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

end Elixir.BeamJQ.ValueLawsTest
