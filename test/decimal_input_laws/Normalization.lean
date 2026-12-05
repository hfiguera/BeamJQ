module

public import Elixir.BeamJQ.DecimalInputLawsTest
public import Elixir.BeamJQ.Decimal

@[expose] public section

namespace Elixir.BeamJQ.DecimalInputLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Decimal
open Erlang.erlang

def decimalBinary (bytes : List UInt8) : Term :=
  .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

theorem decimal_binary_tail (bytes : List UInt8) :
    matchTail (decimalBinary bytes) (.atom "all") 8 = true := by
  simp [decimalBinary, matchTail, bitSize]
  split <;> simp

theorem decimal_first_byte (byte : UInt8) (tail : List UInt8) :
    matchInteger (decimalBinary (byte :: tail)) (.integer 8) 1 false false =
      some (.integer byte.toNat, decimalBinary tail) :=
  matchInteger_byte byte tail _

theorem strip_leading_zeros_preserves_the_remaining_bytes (bytes : List UInt8) :
    «drop_leading_zeros/1» (decimalBinary bytes) = .ok (decimalBinary (bytes.dropWhile (· == 48))) := by
  induction bytes with
  | nil => rw [«drop_leading_zeros/1».eq_def]; rfl
  | cons byte rest ih =>
    rw [«drop_leading_zeros/1».eq_def]
    simp only [decimal_first_byte, extract]
    by_cases zero : byte = 48
    · subst byte
      rw [decimal_binary_tail]
      exact ih
    · have other : (byte.toNat : Int) ≠ 48 := by
        intro h
        apply zero
        apply UInt8.toNat_inj.mp
        exact Int.ofNat_inj.mp h
      simp [other, zero]

theorem strip_positive_sign (digits : List UInt8) :
    «sign/1» (decimalBinary (43 :: digits)) = .ok (.tuple #[Term.false, decimalBinary digits]) := by
  simp only [«sign/1», decimal_first_byte, extract, decimal_binary_tail]
  rfl

theorem strip_negative_sign (digits : List UInt8) :
    «sign/1» (decimalBinary (45 :: digits)) = .ok (.tuple #[Term.true, decimalBinary digits]) := by
  simp only [«sign/1», decimal_first_byte, extract, decimal_binary_tail]
  rfl

theorem normalize_coefficient_preserves_the_significant_digits (bytes : List UInt8) :
    «coefficient/1» (decimalBinary bytes) =
      .ok (decimalBinary (match bytes.dropWhile (· == 48) with | [] => [48] | rest => rest)) := by
  unfold «coefficient/1»
  rw [strip_leading_zeros_preserves_the_remaining_bytes, Lynx.Except.ok_bind]
  cases bytes.dropWhile (· == 48) <;> rfl

def withSign (negative : Bool) (digits : List UInt8) : Term :=
  decimalBinary ((if negative then 45 else 43) :: digits)

private theorem sign_of_signed_digits (negative : Bool) (digits : List UInt8) :
    «sign/1» (withSign negative digits) =
      .ok (.tuple #[if negative then Term.true else Term.false, decimalBinary digits]) := by
  cases negative
  · exact strip_positive_sign digits
  · exact strip_negative_sign digits

private theorem exponent_byte_size (bytes : List UInt8) :
    «byte_size/1» (decimalBinary bytes) = .ok (.integer bytes.length) := by
  simp [decimalBinary, «byte_size/1», ByteArray.size]

theorem all_zero_exponents_are_zero (negative : Bool) (digits : List UInt8)
    (normalized : digits.dropWhile (· == 48) = []) :
    «parse_exponent/1» (withSign negative digits) = .ok (.integer 0) := by
  unfold «parse_exponent/1»
  rw [sign_of_signed_digits, Lynx.Except.ok_bind]
  simp only [strip_leading_zeros_preserves_the_remaining_bytes, normalized, Lynx.Except.ok_bind]
  cases negative <;> rfl

theorem long_exponent_saturates_after_normalization (negative : Bool) (digits : List UInt8)
    (long : 10 < (digits.dropWhile (· == 48)).length) :
    «parse_exponent/1» (withSign negative digits) =
      .ok (.integer (if negative then -1999999998 else 1999999998)) := by
  unfold «parse_exponent/1»
  rw [sign_of_signed_digits, Lynx.Except.ok_bind]
  simp only [strip_leading_zeros_preserves_the_remaining_bytes, Lynx.Except.ok_bind]
  generalize significant : digits.dropWhile (· == 48) = trimmed at long ⊢
  cases trimmed with
  | nil => simp at long
  | cons first rest =>
    have large : (10 : Int) < ((first :: rest).length : Int) := by omega
    simp only [show decimalBinary (first :: rest) = .bitstring ⟨(first :: rest).toArray⟩ 0
        (valid_aligned _) from rfl]
    have size : «byte_size/1» (.bitstring ⟨(first :: rest).toArray⟩ 0 (valid_aligned _)) =
        .ok (.integer (first :: rest).length) := exponent_byte_size (first :: rest)
    simp only [size, Lynx.Except.ok_bind, «>/2_integers», ite_eq_left large,
      Lynx.Except.tryWith_ok, Lynx.Except.pure_eq_ok, Lynx.Except.guard_ok, Term.true]
    cases negative <;> rfl

theorem short_exponent_clamps_the_decoded_value (negative : Bool) (digits : List UInt8)
    (first : UInt8) (rest : List UInt8) (magnitude : Int)
    (normalized : digits.dropWhile (· == 48) = first :: rest)
    (short : (first :: rest).length ≤ 10)
    (decoded : «binary_to_integer/1» (decimalBinary (first :: rest)) = .ok (.integer magnitude)) :
    «parse_exponent/1» (withSign negative digits) =
      .ok (.integer (if negative then -min magnitude 1999999998 else min magnitude 1999999998)) := by
  unfold «parse_exponent/1»
  rw [sign_of_signed_digits, Lynx.Except.ok_bind]
  have bytes : decimalBinary (first :: rest) = .bitstring ⟨(first :: rest).toArray⟩ 0
      (valid_aligned _) := rfl
  have small : ¬ (10 : Int) < ((first :: rest).length : Int) := by omega
  have size := exponent_byte_size (first :: rest)
  rw [bytes] at size decoded
  simp only [strip_leading_zeros_preserves_the_remaining_bytes, normalized, Lynx.Except.ok_bind, bytes,
    size, «>/2_integers», ite_eq_right small, Lynx.Except.tryWith_ok, Lynx.Except.pure_eq_ok,
    Lynx.Except.guard_ok, Term.false, decoded]
  have clamps : «min/2» (.integer magnitude) (.integer 1999999998) =
      .ok (.integer (min magnitude 1999999998)) := by
    simp only [«min/2», Term.compare_integers, Int.isLE_compare, Int.min_def]
    split <;> rfl
  rw [clamps]
  cases negative <;> rfl

set_option maxRecDepth 4000 in
theorem normalization_examples : «exponent_drops_leading_zeros_before_saturating:ensures/0» = .ok Term.true := by
  unfold «exponent_drops_leading_zeros_before_saturating:ensures/0»
  change (do
    let a ← «parse_exponent/1» (decimalBinary [45, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48])
    let b ← «parse_exponent/1» (decimalBinary [43, 49, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48])
    let c ← «parse_exponent/1» (decimalBinary [45, 49, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48])
    «=:=/2» (.tuple #[a, b, c]) (.tuple #[.integer 0, .integer 1999999998, .integer (-1999999998)])) = _
  simp only [«parse_exponent/1», strip_positive_sign, strip_negative_sign, Term.true, Term.false,
    Lynx.Except.ok_bind, strip_leading_zeros_preserves_the_remaining_bytes]
  cbv

theorem coefficient_examples :
    «coefficient_preserves_significant_digits_and_trailing_zeros:ensures/0» = .ok Term.true := by
  unfold «coefficient_preserves_significant_digits_and_trailing_zeros:ensures/0»
  change (do
    let a ← «coefficient/1» (decimalBinary [48, 48, 49, 50, 51, 48, 48])
    let b ← «coefficient/1» (decimalBinary [48, 48, 48, 48])
    «=:=/2» (.tuple #[a, b]) (.tuple #[decimalBinary [49, 50, 51, 48, 48], decimalBinary [48]])) = _
  rw [normalize_coefficient_preserves_the_significant_digits, Lynx.Except.ok_bind,
    normalize_coefficient_preserves_the_significant_digits, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

end Elixir.BeamJQ.DecimalInputLawsTest
