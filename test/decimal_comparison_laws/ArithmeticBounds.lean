module

public import Rounding
public import Lynx.Term.Bitstring.Matching
import all Lynx.Modules.Erlang.erlang.Conversions

@[expose] public section

namespace Elixir.BeamJQ.DecimalComparisonLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Decimal Erlang.erlang

set_option maxRecDepth 4096

private def keptBytes : List UInt8 := [49] ++ List.replicate 14 48 ++ [49, 50]
private def sourceBytes : List UInt8 := keptBytes ++ [53, 48, 49]
private def roundedBytes : List UInt8 := [49] ++ List.replicate 14 48 ++ [49, 51]
private def signTerm (negative : Bool) : Term := if negative then Term.true else Term.false

private theorem encode_decimal_bytes (n : Nat) (bytes : List UInt8) (digitsAgree : decimalBytes n = bytes) :
    «integer_to_binary/1» (.integer n) = .ok (coefficient bytes) := by
  simp only [«integer_to_binary/1», String.toUTF8_eq_toByteArray, Int.toString_eq_repr,
    Int.repr_eq_ite, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
  have same : n.repr.toByteArray = ⟨bytes.toArray⟩ := by
    rw [repr_bytes, digitsAgree]
    exact bytes_of_toList _ _ (by rw [toList_eq_data, List.toList_data_toByteArray])
  have binary_eq (left right : ByteArray) (va : Valid left 0) (vb : Valid right 0) (h : left = right) :
      Term.bitstring left 0 va = Term.bitstring right 0 vb := by subst right; rfl
  exact congrArg Except.ok (binary_eq _ _ _ _ same)

private theorem rounded_decimal_uses_shifted_exponent (exponent : Int) (negative : Bool) (cache : Term) :
    «arithmetic_value/1» (cachedDecimal sourceBytes exponent negative cache) =
      «storage_value/3» (coefficient roundedBytes) (.integer (exponent + 3)) (signTerm negative) := by
  have count : «byte_size/1» (coefficient sourceBytes) = .ok (.integer 20) := rfl
  have binary : «is_binary/1» (coefficient sourceBytes) = .ok Term.true := rfl
  have enough : «>/2» (.integer 20) (.integer 17) = .ok Term.true := rfl
  unfold «arithmetic_value/1» cachedDecimal
  simp only [binary, Lynx.Except.andAlso_true, count, Lynx.Except.ok_bind, enough,
    Lynx.Except.guard_ok, Term.true]
  change «rounded_arithmetic_value/3» (coefficient sourceBytes) (.integer exponent) (signTerm negative) = _
  unfold «rounded_arithmetic_value/3»
  have splitDigits : matchBinary (coefficient sourceBytes) (.integer 17) 8 =
      some (coefficient keptBytes, coefficient [53, 48, 49]) := captures_prefix keptBytes [53, 48, 49]
  rw [splitDigits]
  simp only [extract]
  have discarded : matchInteger (coefficient [53, 48, 49]) (.integer 8) 1 false false =
      some (.integer 53, coefficient [48, 49]) := matchInteger_byte 53 [48, 49] _
  rw [discarded]
  change («binary_to_integer/1» (coefficient keptBytes) >>= _) = _
  have prefixEncoded : «integer_to_binary/1» (.integer 10000000000000012) = .ok (coefficient keptBytes) := by
    exact encode_decimal_bytes 10000000000000012 keptBytes (by decide +kernel)
  have prefixParsed : «binary_to_integer/1» (coefficient keptBytes) = .ok (.integer 10000000000000012) := by
    have readBack := binary_to_integer_integer_to_binary 10000000000000012
    rw [prefixEncoded, Lynx.Except.ok_bind] at readBack
    exact readBack
  rw [prefixParsed, Lynx.Except.ok_bind]
  have rounds : «round_arithmetic_coefficient/3» (.integer 10000000000000012) (.integer 53)
      (coefficient [48, 49]) = .ok (.integer 10000000000000013) := by
    rw [arithmetic_coefficient_rounds_half_even]
    rfl
  rw [rounds, Lynx.Except.ok_bind]
  rw [count, Lynx.Except.ok_bind]
  have adjust : «-/2» (.integer (exponent + 20)) (.integer 17) = .ok (.integer (exponent + 3)) := by
    simp [«-/2_integers»]
    omega
  simp only [«+/2_integers», Lynx.Except.ok_bind, adjust]
  have encoded : «integer_to_binary/1» (.integer 10000000000000013) = .ok (coefficient roundedBytes) := by
    exact encode_decimal_bytes 10000000000000013 roundedBytes (by decide +kernel)
  rw [encoded]
  rfl

private theorem storage_value_checks_adjusted_exponent (digits : List UInt8) (exponent : Int) (sign : Term)
    (notInteger : exponent ≠ 0) :
    «storage_value/3» (coefficient digits) (.integer exponent) sign =
      if (digits.length : Int) + exponent - 1 > 308 then «infinity_value/1» sign
      else if (digits.length : Int) + exponent - 1 < -324 then «signed_zero/1» sign
      else «parse_double/3» (coefficient digits) (.integer exponent) sign := by
  unfold «storage_value/3»
  split
  · rename_i equality
    exact (notInteger (Term.integer.inj equality)).elim
  · rw [coefficient_bytes, Lynx.Except.ok_bind]
    by_cases high : (digits.length : Int) + exponent - 1 > 308
    · simp [«+/2_integers», «-/2_integers», «>/2_integers», high, Term.true]
    · by_cases low : (digits.length : Int) + exponent - 1 < -324 <;>
        simp [«+/2_integers», «-/2_integers», «>/2_integers», «</2_integers», high, low, Term.true, Term.false]

private theorem overflows (exponent : Int) (negative : Bool) (cache : Term) (high : exponent ≥ 290) :
    «arithmetic_value/1» (cachedDecimal sourceBytes exponent negative cache) =
      .ok (.atom (if negative then "negative_infinity" else "positive_infinity")) := by
  rw [rounded_decimal_uses_shifted_exponent, storage_value_checks_adjusted_exponent _ _ _ (by omega)]
  have adjusted : (roundedBytes.length : Int) + (exponent + 3) - 1 > 308 := by
    change 17 + (exponent + 3) - 1 > 308
    omega
  rw [ite_eq_left adjusted]
  cases negative <;> rfl

private theorem underflows (exponent : Int) (negative : Bool) (cache : Term) (low : exponent ≤ -344) :
    «arithmetic_value/1» (cachedDecimal sourceBytes exponent negative cache) = .ok (.float ⟨negative, 0, 0⟩) := by
  rw [rounded_decimal_uses_shifted_exponent, storage_value_checks_adjusted_exponent _ _ _ (by omega)]
  have adjusted : (roundedBytes.length : Int) + (exponent + 3) - 1 < -324 := by
    change 17 + (exponent + 3) - 1 < -324
    omega
  rw [ite_eq_right (by omega), ite_eq_left adjusted]
  cases negative <;> rfl

private theorem integer_argument (value : Term) (actual : «is_integer/1» value = .ok Term.true) :
    ∃ integer, value = .integer integer := by
  cases value <;> simp [«is_integer/1», Term.true, Term.false] at actual
  exact ⟨_, rfl⟩

theorem rounded_overflow_law (exponent cache : Term)
    (required : «rounded_decimal_overflow_preserves_the_sign:requires/2» exponent cache = .ok Term.true) :
    «rounded_decimal_overflow_preserves_the_sign:ensures/2» exponent cache = .ok Term.true := by
  simp only [«rounded_decimal_overflow_preserves_the_sign:requires/2», Term.true,
    Lynx.Except.andAlso_eq_true] at required
  obtain ⟨integer, rfl⟩ := integer_argument exponent required.1
  have high : integer ≥ 290 := by simpa [«>=/2_integers», Term.true, Term.false] using required.2
  unfold «rounded_decimal_overflow_preserves_the_sign:ensures/2»
  change («arithmetic_value/1» (cachedDecimal sourceBytes integer false cache) >>= _) = _
  rw [overflows integer false cache high, Lynx.Except.ok_bind]
  change («arithmetic_value/1» (cachedDecimal sourceBytes integer true cache) >>= _) = _
  rw [overflows integer true cache high]
  rfl

theorem rounded_underflow_law (exponent cache : Term)
    (required : «rounded_decimal_underflow_preserves_the_sign:requires/2» exponent cache = .ok Term.true) :
    «rounded_decimal_underflow_preserves_the_sign:ensures/2» exponent cache = .ok Term.true := by
  simp only [«rounded_decimal_underflow_preserves_the_sign:requires/2», Term.true,
    Lynx.Except.andAlso_eq_true] at required
  obtain ⟨integer, rfl⟩ := integer_argument exponent required.1
  have low : integer ≤ -344 := by simpa [«=</2_integers», Term.true, Term.false] using required.2
  unfold «rounded_decimal_underflow_preserves_the_sign:ensures/2»
  change («arithmetic_value/1» (cachedDecimal sourceBytes integer false cache) >>= _) = _
  rw [underflows integer false cache low, Lynx.Except.ok_bind]
  change («arithmetic_value/1» (cachedDecimal sourceBytes integer true cache) >>= _) = _
  rw [underflows integer true cache low]
  rfl

end Elixir.BeamJQ.DecimalComparisonLawsTest
