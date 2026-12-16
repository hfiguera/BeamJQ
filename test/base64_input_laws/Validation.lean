module

public import Elixir.BeamJQ.Base64InputLawsTest
public import Elixir.BeamJQ.Format
public import Lynx.Modules.Erlang.binary

@[expose] public section

namespace Elixir.BeamJQ.Base64InputLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Format Erlang.erlang

def binary (bytes : List UInt8) : Term := .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

def truth (flag : Bool) : Term := if flag then Term.true else Term.false

def alphabet (byte : UInt8) : Bool :=
  let i : Int := byte.toNat
  decide ((65 ≤ i ∧ i ≤ 90) ∨ (97 ≤ i ∧ i ≤ 122) ∨ (48 ≤ i ∧ i ≤ 57) ∨ i = 43 ∨ i = 47)

set_option maxRecDepth 8192 in
private theorem table_is_the_alphabet :
    lynx_literal_d3dx5aex =
      .tuple (((List.range 256).map fun index => truth (alphabet (UInt8.ofNat index))).toArray) := by
  rfl

private theorem table_lookup (byte : UInt8) :
    «element/2» (.integer ((byte.toNat : Int) + 1)) lynx_literal_d3dx5aex =
      .ok (truth (alphabet byte)) := by
  have positive : (1 : Int) ≤ (byte.toNat : Int) + 1 := by omega
  have inBounds := byte.toNat_lt
  simp [table_is_the_alphabet, «element/2», positive, inBounds]

private theorem and_truth (left right : Bool) :
    Lynx.Except.andAlso (.ok (truth left)) (.ok (truth right)) true = .ok (truth (left && right)) := by
  cases left <;> cases right <;> rfl

private theorem next_byte (byte : UInt8) (rest : List UInt8) :
    matchInteger (binary (byte :: rest)) (.integer 8) 1 false false =
      some (.integer byte.toNat, binary rest) := matchInteger_byte byte rest _

private theorem full_tail (bytes : List UInt8) : matchTail (binary bytes) (.atom "all") 8 = true := by
  simp [matchTail, binary, bitSize]
  split <;> simp

private theorem empty_has_no_byte :
    matchInteger (binary []) (.integer 8) 1 false false = none := rfl

private theorem scan_short_tail (byte : UInt8) (rest : List UInt8) (short : rest.length < 7) :
    «valid_base64_digits?/1» (binary (byte :: rest)) =
      Lynx.Except.andAlso (.ok (truth (alphabet byte))) («valid_base64_digits?/1» (binary rest)) true := by
  rw [«valid_base64_digits?/1».eq_def]
  rcases rest with _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp at short; omega) | skip
  all_goals
    simp only [next_byte, empty_has_no_byte, extract, full_tail, «+/2_integers», Lynx.Except.ok_bind,
      table_lookup]

private theorem scan_eight_bytes (a b c d e f g h : UInt8) (rest : List UInt8) :
    «valid_base64_digits?/1» (binary (a :: b :: c :: d :: e :: f :: g :: h :: rest)) =
      Lynx.Except.andAlso (.ok (truth ([a, b, c, d, e, f, g, h].all alphabet)))
        («valid_base64_digits?/1» (binary rest)) true := by
  rw [«valid_base64_digits?/1».eq_def]
  simp only [next_byte, extract, full_tail, «+/2_integers», Lynx.Except.ok_bind, table_lookup, and_truth,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

theorem validator_accepts_exactly_the_alphabet (bytes : List UInt8) :
    «valid_base64_digits?/1» (binary bytes) = .ok (truth (bytes.all alphabet)) := by
  cases bytes with
  | nil =>
    rw [«valid_base64_digits?/1».eq_def]
    rfl
  | cons byte rest =>
    by_cases short : rest.length < 7
    · rw [scan_short_tail byte rest short, validator_accepts_exactly_the_alphabet rest, and_truth]
      rfl
    · rcases rest with _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, rest⟩⟩⟩⟩⟩⟩⟩
      all_goals simp at short
      rw [scan_eight_bytes, validator_accepts_exactly_the_alphabet rest, and_truth]
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]
termination_by bytes.length

def validation (digits : List UInt8) : Term :=
  if !(digits.all alphabet) then
    .tuple #[.atom "error", binary "is not valid base64 data".toUTF8.data.toList]
  else if digits.length % 4 = 1 then
    .tuple #[.atom "error", binary "trailing base64 byte found".toUTF8.data.toList]
  else
    .tuple #[.atom "ok", binary digits]

private theorem classification_after_split (input digits padding : Term) (bytes : List UInt8)
    (data : digits = binary bytes)
    (split : Erlang.binary.«split/2» input (binary [61]) = .ok (Term.cons digits padding)) :
    «base64_input/1» input = .ok (validation bytes) := by
  subst digits
  unfold «base64_input/1»
  change (Erlang.binary.«split/2» input (binary [61]) >>= _) = _
  rw [split, Lynx.Except.ok_bind]
  simp only [validator_accepts_exactly_the_alphabet, Lynx.Except.ok_bind]
  cases good : bytes.all alphabet
  · simp [good, truth, validation]
    rfl
  · have size : «byte_size/1» (binary bytes) = .ok (.integer bytes.length) := by
      simp [«byte_size/1», binary, ByteArray.size]
    simp [truth, Term.true, size]
    by_cases trailing : bytes.length % 4 = 1
    · have same : (bytes.length : Int) % 4 = 1 := by omega
      simp [same, validation, good, trailing]
      rfl
    · have different : (bytes.length : Int) % 4 ≠ 1 := by omega
      simp [different, validation, good, trailing]

theorem before_padding (before after : List UInt8) (absent : 61 ∉ before) :
    «base64_input/1» (binary (before ++ 61 :: after)) = .ok (validation before) := by
  exact classification_after_split _ _ _ _ rfl (Erlang.binary.split_first 61 before after absent)

theorem without_padding (bytes : List UInt8) (absent : 61 ∉ bytes) :
    «base64_input/1» (binary bytes) = .ok (validation bytes) := by
  exact classification_after_split _ _ _ _ rfl (Erlang.binary.split_absent 61 bytes absent)

theorem base64_input_examples (suffix : Term)
    (typed : «base64_validation_uses_the_prefix_and_prioritizes_invalid_digits:requires/1» suffix = .ok Term.true) :
    «base64_validation_uses_the_prefix_and_prioritizes_invalid_digits:ensures/1» suffix = .ok Term.true := by
  cases suffix <;> simp [«base64_validation_uses_the_prefix_and_prioritizes_invalid_digits:requires/1»,
    «is_binary/1», Term.true, Term.false] at typed
  rename_i bytes bits valid
  by_cases aligned : bits = 0
  case neg => simp [aligned] at typed
  subst bits
  obtain ⟨data⟩ := bytes
  have mark : integerSegment (.integer 388379539005) (.integer 40) 1 false = .ok (binary [90,109,57,118,61]) := rfl
  have joined := append_bytes [90,109,57,118,61] data.toList
  simp [binary] at joined mark

  simp only [«base64_validation_uses_the_prefix_and_prioritizes_invalid_digits:ensures/1», mark, binarySegment_aligned, Except.bind, joined, Lynx.Except.ok_bind]
  change («base64_input/1» (binary ([90, 109, 57, 118] ++ 61 :: data.toList)) >>= _) = _
  rw [before_padding _ _ (by decide), Lynx.Except.ok_bind]
  change («base64_input/1» (binary ([] ++ 61 :: [])) >>= _) = _
  rw [before_padding _ _ (by decide), Lynx.Except.ok_bind]
  change («base64_input/1» (binary ([90] ++ 61 :: [])) >>= _) = _
  rw [before_padding _ _ (by decide), Lynx.Except.ok_bind]
  change («base64_input/1» (binary ([63] ++ 61 :: [])) >>= _) = _
  rw [before_padding _ _ (by decide), Lynx.Except.ok_bind]
  exact «=:=/2_self» _

end Elixir.BeamJQ.Base64InputLawsTest
