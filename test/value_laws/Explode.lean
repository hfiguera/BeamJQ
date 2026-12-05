module

public import Elixir.BeamJQ.ValueLawsTest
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

def codepointTerms (values : List Nat) : Term :=
  Term.list (values.map fun (value : Nat) => .tuple #[.atom "number", .integer value])

def explodeResult (values : List Nat) : Term :=
  .tuple #[.atom "ok", .tuple #[.atom "array", codepointTerms values]]

theorem empty_binary : ofBits [] = .bitstring ⟨#[]⟩ 0 (valid_aligned _) := by
  have same := ofBits_toBits_aligned (⟨#[]⟩ : ByteArray)
  exact same

theorem empty_utf8 : matchUtf8 (ofBits []) = none := by
  unfold matchUtf8 ofBits
  simp only [pack_toBits]
  rfl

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
