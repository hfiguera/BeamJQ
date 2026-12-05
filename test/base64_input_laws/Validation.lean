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

private theorem range_matches (value low high : Int) :
    Lynx.Except.andAlso («is_integer/1» (.integer value))
      (Lynx.Except.andAlso («>=/2» (.integer value) (.integer low))
        («=</2» (.integer value) (.integer high))) =
      .ok (truth (decide (low ≤ value ∧ value ≤ high))) := by
  by_cases a : low ≤ value <;> by_cases b : value ≤ high <;>
    simp [«is_integer/1», a, b, truth, Term.true, Term.false]

private theorem next_byte (byte : UInt8) (rest : List UInt8) :
    matchInteger (binary (byte :: rest)) (.integer 8) 1 false false =
      some (.integer byte.toNat, binary rest) := matchInteger_byte byte rest _

private theorem full_tail (bytes : List UInt8) : matchTail (binary bytes) (.atom "all") 8 = true := by
  simp [matchTail, binary, bitSize]
  split <;> simp

private theorem nonempty_has_more_bytes (byte : UInt8) (rest : List UInt8) :
    matchEnd (binary (byte :: rest)) = false := by
  simp [matchEnd, binary, bitSize, ByteArray.size]

theorem validator_accepts_exactly_the_alphabet (bytes : List UInt8) :
    «valid_base64_digits?/1» (binary bytes) = .ok (truth (bytes.all alphabet)) := by
  induction bytes with
  | nil =>
    rw [«valid_base64_digits?/1».eq_def]
    rfl
  | cons byte rest ih =>
    rw [«valid_base64_digits?/1».eq_def]
    simp only [nonempty_has_more_bytes, next_byte, extract, full_tail, range_matches, ih, List.all_cons,
      alphabet]
    by_cases upper : (65 : Int) ≤ byte.toNat ∧ (byte.toNat : Int) ≤ 90 <;>
      by_cases lower : (97 : Int) ≤ byte.toNat ∧ (byte.toNat : Int) ≤ 122 <;>
      by_cases digit : (48 : Int) ≤ byte.toNat ∧ (byte.toNat : Int) ≤ 57 <;>
      by_cases plus : (byte.toNat : Int) = 43 <;>
      by_cases slash : (byte.toNat : Int) = 47 <;>
      cases good : rest.all alphabet <;>
      simp_all [truth, Term.true, Term.false]
    have notUpper : ¬ ((65 : Int) ≤ byte.toNat ∧ (byte.toNat : Int) ≤ 90) := by omega
    have notLower : ¬ ((97 : Int) ≤ byte.toNat ∧ (byte.toNat : Int) ≤ 122) := by omega
    have notDigit : ¬ ((48 : Int) ≤ byte.toNat ∧ (byte.toNat : Int) ≤ 57) := by omega
    simp [notUpper, notLower, notDigit]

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

theorem base64_input_examples :
    «base64_validation_uses_the_prefix_and_prioritizes_invalid_digits:ensures/0» = .ok Term.true := by
  unfold «base64_validation_uses_the_prefix_and_prioritizes_invalid_digits:ensures/0»
  change («base64_input/1» (binary ([90, 109, 57, 118] ++ 61 :: [61, 105, 103, 110, 111, 114, 101, 100])) >>= _) = _
  rw [before_padding _ _ (by decide), Lynx.Except.ok_bind]
  change («base64_input/1» (binary ([] ++ 61 :: [])) >>= _) = _
  rw [before_padding _ _ (by decide), Lynx.Except.ok_bind]
  change («base64_input/1» (binary ([90] ++ 61 :: [])) >>= _) = _
  rw [before_padding _ _ (by decide), Lynx.Except.ok_bind]
  change («base64_input/1» (binary ([63] ++ 61 :: [])) >>= _) = _
  rw [before_padding _ _ (by decide), Lynx.Except.ok_bind]
  exact «=:=/2_self» _

end Elixir.BeamJQ.Base64InputLawsTest
