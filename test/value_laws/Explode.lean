module

public import Elixir.BeamJQ.ValueLawsTest
public import Utf8Slice

@[expose] public section

namespace Elixir.BeamJQ.ValueLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Value
open Erlang.erlang

def codepointTerms (values : List Nat) : Term :=
  Term.list (values.map fun (value : Nat) => .tuple #[.atom "number", .integer value])

def explodeResult (values : List Nat) : Term :=
  .tuple #[.atom "ok", .tuple #[.atom "array", codepointTerms values]]

private theorem explode_scan_matches {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) :
    «-explode/1-lc$^0/1-/1» (ofBits bits) = .ok (codepointTerms values) := by
  induction encoding with
  | empty =>
    rw [«-explode/1-lc$^0/1-/1»]
    simp [empty_utf8, extract, matchTail_bits, codepointTerms]
  | cons _ _ matched _ ih =>
    rw [«-explode/1-lc$^0/1-/1»]
    simp [matched, extract, matchTail_bits, ih, codepointTerms, Term.list]

theorem explode_decodes_sequence {values : List Nat} {bits : List Bool} (encoding : Utf8Sequence values bits) :
    «explode/1» (ofBits bits) = .ok (explodeResult values) := by
  rw [utf8_sequence_binary encoding]
  unfold «explode/1»
  change («-explode/1-lc$^0/1-/1» (.bitstring (pack bits) 0 (valid_aligned _)) >>= _) = _
  rw [← utf8_sequence_binary encoding, explode_scan_matches encoding]
  rfl

theorem explode_round_trips_unicode_scalars (values : List Nat) (valid : ∀ n ∈ values, scalar n) :
    ∃ bits, Utf8Sequence values bits ∧ «explode/1» (ofBits bits) = .ok (explodeResult values) := by
  obtain ⟨bits, encoding⟩ := utf8_sequence_exists values valid
  exact ⟨bits, encoding, explode_decodes_sequence encoding⟩

theorem explode_empty_law : «explode_accepts_the_empty_binary:ensures/0» = .ok Term.true := by
  have decoded := explode_decodes_sequence Utf8Sequence.empty
  rw [empty_binary] at decoded
  unfold «explode_accepts_the_empty_binary:ensures/0»
  rw [decoded, Lynx.Except.ok_bind]
  simp [explodeResult, codepointTerms, «=:=/2»]

theorem scalar_from_explode_requirements (codepoint : Term)
    (required : «explode_decodes_a_utf8_scalar:requires/1» codepoint = .ok Term.true) :
    ∃ value : Nat, codepoint = .integer value ∧ scalar value := by
  unfold «explode_decodes_a_utf8_scalar:requires/1» at required
  cases codepoint <;> simp [«is_integer/1», Term.true, Term.false] at required
  rename_i value
  obtain ⟨nonnegative, bounded, outsideSurrogates⟩ := required
  obtain ⟨value, rfl⟩ := Int.eq_ofNat_of_zero_le nonnegative
  have inRange : value ≤ 0x10ffff := Int.ofNat_le.mp bounded
  have unicode : value < 0xd800 ∨ 0xdfff < value := by
    by_cases lower : value < 0xd800
    · exact Or.inl lower
    · exact Or.inr (Int.ofNat_lt.mp (outsideSurrogates (Int.ofNat_le.mpr (Nat.le_of_not_lt lower))))
  exact ⟨value, rfl, inRange, unicode⟩

theorem explode_scalar_law (codepoint : Term)
    (required : «explode_decodes_a_utf8_scalar:requires/1» codepoint = .ok Term.true) :
    «explode_decodes_a_utf8_scalar:ensures/1» codepoint = .ok Term.true := by
  obtain ⟨value, rfl, inRange, unicode⟩ := scalar_from_explode_requirements codepoint required
  obtain ⟨bits, encoded, aligned, matched⟩ := matchUtf8_construct value [] inRange unicode
  have sequence : Utf8Sequence [value] bits := by
    simpa only [List.append_nil] using Utf8Sequence.cons encoded aligned matched Utf8Sequence.empty
  unfold «explode_decodes_a_utf8_scalar:ensures/1»
  rw [encoded, Lynx.Except.ok_bind, explode_decodes_sequence sequence, Lynx.Except.ok_bind]
  simp [explodeResult, codepointTerms, «=:=/2»]

end Elixir.BeamJQ.ValueLawsTest
