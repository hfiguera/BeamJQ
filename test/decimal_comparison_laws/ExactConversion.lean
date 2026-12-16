module

public import DecimalStorage
import all Lynx.Modules.Erlang.erlang.Conversions

@[expose] public section

namespace Elixir.BeamJQ.DecimalComparisonLawsTest

open Lynx (Term)
open Lynx.Conversions
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Decimal Erlang.erlang

abbrev DecimalDigits (digits : List UInt8) : Prop := ∀ digit ∈ digits, 48 ≤ digit ∧ digit ≤ 57

def digitValue (digits : List UInt8) : Nat :=
  digits.foldl (fun value byte => value * 10 + (byte.toNat - 48)) 0

def decimalText (n : Nat) : List UInt8 := n.repr.toByteArray.toList

private theorem decimal_text_bytes (n : Nat) : decimalText n = decimalBytes n := by
  have digit (d : Nat) (small : d < 10) :
      String.utf8EncodeChar d.digitChar = [UInt8.ofNat (48 + d)] := by
    simp only [String.utf8EncodeChar, show d.digitChar.val.toNat = 48 + d from Nat.toNat_digitChar_of_lt_ten small,
      show 48 + d ≤ 127 by omega, ite_true]
  have encoded (m : Nat) : (Nat.toDigits 10 m).utf8Encode = (decimalBytes m).toByteArray := by
    induction m using Nat.strongRecOn with
    | ind m smaller =>
      rw [Nat.toDigits_eq_ite (by decide), decimalBytes]
      split
      · simp [List.utf8Encode_singleton, digit m ‹_›]
      · rw [List.utf8Encode_append, smaller (m / 10) (by omega), List.utf8Encode_singleton,
          digit (m % 10) (Nat.mod_lt _ (by decide)), List.toByteArray_append]
  rw [decimalText, Nat.repr_eq_ofList_toDigits, String.toByteArray_ofList, encoded,
    toList_eq_data, List.toList_data_toByteArray]

theorem decimal_text_valid (n : Nat) : DecimalDigits (decimalText n) := by
  rw [decimal_text_bytes]
  intro digit member
  simpa [isDigit, Bool.and_eq_true] using decimalBytes_digits n digit member

theorem decimal_text_nonempty (n : Nat) : decimalText n ≠ [] := by
  rw [decimal_text_bytes]
  exact decimalBytes_ne_nil n

private theorem decimal_text_value (n : Nat) : digitValue (decimalText n) = n := by
  rw [decimal_text_bytes]
  exact decimalBytes_value n

theorem encode_natural (n : Nat) :
    «integer_to_binary/1» (.integer n) = .ok (coefficient (decimalText n)) := by
  simp [«integer_to_binary/1», signedRadix_decimal, decimal_text_bytes, coefficient]

theorem decimal_text_zero : decimalText 0 = [48] := by
  rw [decimal_text_bytes, decimalBytes_zero]

theorem decimal_text_one : decimalText 1 = [49] := by
  rw [decimal_text_bytes]
  decide +kernel

theorem read_coefficient (digits : List UInt8) (nonempty : digits ≠ [])
    (valid : DecimalDigits digits) :
    «binary_to_integer/1» (coefficient digits) = .ok (.integer (digitValue digits)) := by
  have all : ∀ digit ∈ digits, isDigit digit = true := by
    intro digit member
    have bounded := valid digit member
    simp [isDigit, bounded.1, bounded.2]
  have unsigned : splitSign digits = (false, digits) := by
    cases digits with
    | nil => rfl
    | cons head tail =>
      have digit := valid head List.mem_cons_self
      unfold splitSign
      split
      · rename_i _ matched
        have bad : head = (45 : UInt8) := (List.cons.inj matched).1
        exact ((by decide : ¬ (48 : UInt8) ≤ 45) (bad ▸ digit.1)).elim
      · rename_i _ matched
        have bad : head = (43 : UInt8) := (List.cons.inj matched).1
        exact ((by decide : ¬ (48 : UInt8) ≤ 43) (bad ▸ digit.1)).elim
      · rfl
  simp only [«binary_to_integer/1», coefficient, toList_eq_data, integerText, unsigned,
    digitsValue_eq nonempty all, digitValue, Bool.false_eq_true, ↓reduceIte]
  rfl

def roundedCoefficient (kept : List UInt8) (next : UInt8) (remaining : List UInt8) : Nat :=
  let n := digitValue kept
  if roundsUp n next.toNat remaining then n + 1 else n

def shiftedExponent (exponent : Int) (discarded : List UInt8) : Int := exponent + discarded.length + 1

theorem short_decimal_uses_cache (digits : List UInt8) (exponent : Int) (negative : Bool) (cache : Term)
    (short : digits.length ≤ 17) :
    «arithmetic_value/1» (cachedDecimal digits exponent negative cache) = .ok cache := by
  have count := coefficient_bytes digits
  have within : ¬ (17 : Int) < (digits.length : Int) := by omega
  have bytes : «is_binary/1» (coefficient digits) = .ok Term.true := rfl
  unfold «arithmetic_value/1» cachedDecimal
  simp [bytes, count, «>/2_integers», within, Term.true, Term.false,
    Lynx.Except.andAlso, «value/1»]

theorem long_decimal_uses_rounded_coefficient (kept : List UInt8) (next : UInt8) (remaining : List UInt8)
    (exponent : Int) (negative : Bool) (cache : Term)
    (precision : kept.length = 17) (valid : DecimalDigits kept) :
    «arithmetic_value/1» (cachedDecimal (kept ++ next :: remaining) exponent negative cache) =
      «storage_value/3» (coefficient (decimalText (roundedCoefficient kept next remaining)))
        (.integer (shiftedExponent exponent remaining)) (signTerm negative) := by
  have binary : «is_binary/1» (coefficient (kept ++ next :: remaining)) = .ok Term.true := rfl
  have count := coefficient_bytes (kept ++ next :: remaining)
  have more : (17 : Int) < ((kept ++ next :: remaining).length : Int) := by simp [precision]; omega
  unfold «arithmetic_value/1» cachedDecimal
  simp only [binary, Lynx.Except.andAlso_true, count, Lynx.Except.ok_bind, «>/2_integers», more,
    ↓reduceIte, Lynx.Except.guard_ok, Term.true]
  change «rounded_arithmetic_value/3» (coefficient (kept ++ next :: remaining)) (.integer exponent)
    (signTerm negative) = _
  unfold «rounded_arithmetic_value/3»
  have splitPrefix : matchBinary (coefficient (kept ++ next :: remaining)) (.integer 17) 8 =
      some (coefficient kept, coefficient (next :: remaining)) := by
    have captured := captures_prefix kept (next :: remaining)
    rw [precision] at captured
    exact captured
  rw [splitPrefix]
  simp only [extract]
  rw [show matchInteger (coefficient (next :: remaining)) (.integer 8) 1 false false =
      some (.integer next.toNat, coefficient remaining) from matchInteger_byte next remaining _]
  have full : matchTail (coefficient remaining) (.atom "all") 8 = true := by
    simp [coefficient, matchTail, bitSize]
    split <;> simp
  simp only [full]
  change («binary_to_integer/1» (coefficient kept) >>= _) = _
  have nonempty : kept ≠ [] := by intro empty; simp [empty] at precision
  rw [read_coefficient kept nonempty valid, Lynx.Except.ok_bind, arithmetic_coefficient_rounds_half_even]
  have round : (if roundsUp (digitValue kept) next.toNat remaining then (digitValue kept : Int) + 1
      else digitValue kept) = (roundedCoefficient kept next remaining : Int) := by
    unfold roundedCoefficient
    split <;> simp_all
  rw [round, Lynx.Except.ok_bind, count, Lynx.Except.ok_bind]
  have adjust : exponent + ((kept ++ next :: remaining).length : Int) - 17 =
      shiftedExponent exponent remaining := by simp [shiftedExponent, precision]; omega
  have encoded : «integer_to_binary/1» (.integer (roundedCoefficient kept next remaining)) =
      .ok (coefficient (decimalText (roundedCoefficient kept next remaining))) := by
    exact encode_natural _
  simp only [«+/2_integers», «-/2_integers», adjust, Lynx.Except.ok_bind, encoded]

def cacheForDigits (digits : List UInt8) (exponent : Int) (negative : Bool) : Term :=
  if exponent = 0 then .integer (if negative then -(digitValue digits : Int) else digitValue digits)
  else
    let adjusted := digits.length + exponent - 1
    if adjusted > 308 then .atom (if negative then "negative_infinity" else "positive_infinity")
    else if adjusted < -324 then .float ⟨negative, 0, 0⟩
    else
      match Term.FiniteFloat.ofScientific negative (digitValue digits * 10) (exponent - 1) with
      | some rounded => .float rounded
      | none => .atom (if negative then "negative_infinity" else "positive_infinity")

def storedNumber (mantissa : Nat) (exponent : Int) (negative : Bool) : Term :=
  cacheForDigits (decimalText mantissa) exponent negative

theorem stores_digit_number (digits : List UInt8) (exponent : Int) (negative : Bool)
    (nonempty : digits ≠ []) (valid : DecimalDigits digits) :
    «storage_value/3» (coefficient (digits)) (.integer exponent) (signTerm negative) =
      .ok (cacheForDigits digits exponent negative) := by
  unfold cacheForDigits
  by_cases zero : exponent = 0
  · subst exponent
    rw [ite_eq_left rfl]
    have segment (bytes : List UInt8) : binarySegment (coefficient bytes) (.atom "all") 8 =
        .ok (coefficient bytes) := binarySegment_aligned _
    have joined (left right : List UInt8) : append (coefficient left) (coefficient right) =
        .ok (coefficient (left ++ right)) := append_bytes left right
    have parsed := read_coefficient digits nonempty valid
    cases negative
    · unfold «storage_value/3» signTerm «sign_prefix/1»
      simp only [Term.false]
      change ((binarySegment (coefficient []) (.atom "all") 8 >>= fun left =>
        binarySegment (coefficient (digits)) (.atom "all") 8 >>= fun right =>
          append left right) >>= «binary_to_integer/1») = _
      simp only [segment, Lynx.Except.ok_bind, joined, List.nil_append, parsed, Bool.false_eq_true,
        ite_false]
    · unfold «storage_value/3» signTerm «sign_prefix/1»
      simp only [↓reduceIte, Term.true]
      change ((binarySegment (coefficient [45]) (.atom "all") 8 >>= fun left =>
        binarySegment (coefficient (digits)) (.atom "all") 8 >>= fun right =>
          append left right) >>= «binary_to_integer/1») = _
      simp only [segment, Lynx.Except.ok_bind, joined]
      have allDigits : ∀ digit ∈ digits, isDigit digit = true := by
        intro digit member
        have range := valid digit member
        simp [isDigit, range.1, range.2]
      have decoded : «binary_to_integer/1» (coefficient (45 :: digits)) =
          .ok (.integer (-(digitValue digits : Int))) := by
        unfold «binary_to_integer/1» coefficient
        simp only [toList_eq_data, integerText, splitSign, digitsValue_eq nonempty allDigits]
        rfl
      exact decoded
  · rw [ite_eq_right zero, storage_value_checks_adjusted_exponent _ _ _ zero]
    by_cases high : (digits).length + exponent - 1 > 308
    · rw [ite_eq_left high, ite_eq_left high]
      cases negative <;> rfl
    · rw [ite_eq_right high, ite_eq_right high]
      by_cases low : (digits).length + exponent - 1 < -324
      · rw [ite_eq_left low, ite_eq_left low]
        cases negative <;> rfl
      · rw [ite_eq_right low, ite_eq_right low,
          parse_double_follows_scientific_rounding _ _ _ nonempty]
        · have count : scientificMantissa digits = digitValue digits * 10 := by
            unfold scientificMantissa
            rw [List.foldl_append]
            rfl
          rw [count]; rfl
        · exact valid

theorem stores_rounded_number (mantissa : Nat) (exponent : Int) (negative : Bool) :
    «storage_value/3» (coefficient (decimalText mantissa)) (.integer exponent) (signTerm negative) =
      .ok (storedNumber mantissa exponent negative) := by
  exact stores_digit_number _ _ _ (decimal_text_nonempty mantissa) (decimal_text_valid mantissa)

theorem stored_number_overflows_at_large_exponents (mantissa : Nat) (exponent : Int)
    (negative : Bool) (large : 309 < exponent) :
    storedNumber mantissa exponent negative =
      .atom (if negative then "negative_infinity" else "positive_infinity") := by
  have adjusted : (decimalText mantissa).length + exponent - 1 > (308 : Int) := by omega
  simp [storedNumber, cacheForDigits, show exponent ≠ 0 by omega, adjusted]

theorem long_decimal_conversion (kept : List UInt8) (next : UInt8) (remaining : List UInt8)
    (exponent : Int) (negative : Bool) (cache : Term)
    (precision : kept.length = 17) (valid : DecimalDigits kept) :
    «arithmetic_value/1» (cachedDecimal (kept ++ next :: remaining) exponent negative cache) =
      .ok (storedNumber (roundedCoefficient kept next remaining) (shiftedExponent exponent remaining) negative) := by
  rw [long_decimal_uses_rounded_coefficient _ _ _ _ _ _ precision valid, stores_rounded_number]

end Elixir.BeamJQ.DecimalComparisonLawsTest
