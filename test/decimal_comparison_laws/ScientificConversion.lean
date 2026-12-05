module

public import ArithmeticBounds
import all Lynx.Modules.Erlang.erlang.Conversions
import all Lynx.Term.FiniteFloat

@[expose] public section

namespace Elixir.BeamJQ.DecimalComparisonLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Decimal Erlang.erlang

set_option maxRecDepth 4096

private theorem exponent_bytes (exponent : Int) :
    «integer_to_binary/1» (.integer exponent) = .ok (coefficient (intBytes exponent)) := by
  have same : exponent.repr.toByteArray = ⟨(intBytes exponent).toArray⟩ := by
    apply bytes_of_toList
    rw [Int.repr_eq_ite]
    by_cases negative : exponent < 0
    · have abs : (-exponent).toNat = exponent.natAbs := by omega
      simp only [show ¬0 ≤ exponent by omega, ite_false, String.toByteArray_append, repr_bytes,
        abs, toList_eq_data, ByteArray.data_append, Array.toList_append, List.toList_data_toByteArray,
        intBytes, negative, ite_true]
      rfl
    · simp only [show 0 ≤ exponent by omega, ite_true, repr_bytes, toList_eq_data,
        List.toList_data_toByteArray, intBytes, negative, ite_false]
  simp only [«integer_to_binary/1», String.toUTF8_eq_toByteArray, Int.toString_eq_repr]
  have binary_eq (left right : ByteArray) (va : Valid left 0) (vb : Valid right 0) (h : left = right) :
      Term.bitstring left 0 va = Term.bitstring right 0 vb := by subst right; rfl
  exact congrArg Except.ok (binary_eq _ _ _ _ same)

private def signedBytes (negative : Bool) : List UInt8 := if negative then [45] else []

private def scientificBytes (negative : Bool) (digits : List UInt8) (exponent : Int) : List UInt8 :=
  signedBytes negative ++ (digits ++ ([46, 48, 101] ++ intBytes exponent))

private theorem parse_double_receives_scientific_text (digits : List UInt8) (exponent : Int) (negative : Bool) :
    «parse_double/3» (coefficient digits) (.integer exponent) (signTerm negative) =
      Lynx.Except.tryWith («binary_to_float/1» (coefficient (scientificBytes negative digits exponent)))
        (fun value => pure value)
        (fun error =>
          match error.classTerm, error.reason, error with
          | .atom "error", .atom "badarg", _ => «infinity_value/1» (signTerm negative)
          | _, reason, exception => .error (exception.withReason reason)) := by
  unfold «parse_double/3»
  have sign : «sign_prefix/1» (signTerm negative) = .ok (coefficient (signedBytes negative)) := by
    cases negative <;> rfl
  rw [sign, Lynx.Except.ok_bind, exponent_bytes, Lynx.Except.ok_bind]
  have segment (bytes : List UInt8) : binarySegment (coefficient bytes) (.atom "all") 8 =
      .ok (coefficient bytes) := binarySegment_aligned _
  have literal : integerSegment (.integer 3027045) (.integer 24) 1 false =
      .ok (coefficient [46, 48, 101]) := rfl
  have appendEach (a b : List UInt8) : append (coefficient a) (coefficient b) =
      .ok (coefficient (a ++ b)) := append_bytes a b
  simp only [segment, literal, appendEach, Except.bind, Lynx.Except.ok_bind, scientificBytes]
  rfl

def scientificMantissa (digits : List UInt8) : Nat :=
  (digits ++ [48]).foldl (fun value (digit : UInt8) => value * 10 + (digit.toNat - 48)) 0

/-- The production conversion uses the modeled binary64 rounding of the written
decimal magnitude, and recovers the original sign when conversion overflows. -/
theorem parse_double_follows_scientific_rounding (digits : List UInt8) (exponent : Int) (negative : Bool)
    (nonempty : digits ≠ []) (decimal : ∀ digit ∈ digits, 48 ≤ digit ∧ digit ≤ 57) :
    «parse_double/3» (coefficient digits) (.integer exponent) (signTerm negative) =
      .ok (match Term.FiniteFloat.ofScientific negative (scientificMantissa digits) (exponent - 1) with
        | some rounded => .float rounded
        | none => .atom (if negative then "negative_infinity" else "positive_infinity")) := by
  rw [parse_double_receives_scientific_text]
  have allDigits : ∀ digit ∈ digits, isDigit digit = true := by
    intro digit member
    have bounds := decimal digit member
    simp [isDigit, bounds.1, bounds.2]
  have parsed : parseFloat (scientificBytes negative digits exponent) =
      some (negative, (digits ++ [48]).foldl digitStep 0, exponent - 1) := by
    have lastDigit : ∀ digit ∈ ([48] : List UInt8), isDigit digit = true := by
      intro digit member
      simp only [List.mem_singleton] at member
      subst digit
      rfl
    exact parseFloat_parts negative nonempty allDigits (by decide) lastDigit (Or.inr ⟨exponent, rfl, rfl⟩)
  have call : «binary_to_float/1» (coefficient (scientificBytes negative digits exponent)) =
      (match Term.FiniteFloat.ofScientific negative (scientificMantissa digits) (exponent - 1) with
        | some value => .ok (.float value)
        | none => .error (.error (.atom "badarg"))) := by
    unfold «binary_to_float/1» coefficient
    simp only [toList_eq_data, parsed]
    rfl
  rw [call]
  cases rounded : Term.FiniteFloat.ofScientific negative (scientificMantissa digits) (exponent - 1)
  · cases negative <;> rfl
  · rfl

private theorem finite_decimal (negative : Bool) (cache : Term) :
    «arithmetic_value/1» (cachedDecimal sourceBytes (-19) negative cache) =
      .ok (.float ⟨negative, 1023, 6⟩) := by
  rw [rounded_decimal_uses_shifted_exponent, storage_value_checks_adjusted_exponent _ _ _ (by decide)]
  change «parse_double/3» (coefficient roundedBytes) (.integer (-16)) (signTerm negative) = _
  have everyDigit : ∀ digit ∈ roundedBytes, isDigit digit = true := by
    rw [← List.all_eq_true]
    decide +kernel
  have accepted : ∀ digit ∈ roundedBytes, 48 ≤ digit ∧ digit ≤ 57 := by
    intro digit member
    simpa [isDigit] using everyDigit digit member
  rw [parse_double_follows_scientific_rounding _ _ _ (by decide) accepted]
  have mantissa : scientificMantissa roundedBytes = 100000000000000130 := by decide +kernel
  have bits : (Float.Model.ofScientific 100000000000000130 (-17)).toBits.toNat = 1023 * 2^52 + 6 := by decide +kernel
  have positive : Term.FiniteFloat.ofScientific false (scientificMantissa roundedBytes) (-16 - 1) =
      some ⟨false, 1023, 6⟩ := by
    rw [mantissa]
    unfold Term.FiniteFloat.ofScientific
    exact Lynx.Term.FiniteFloat.ofModel_bits bits (by decide)
  have encoded : Term.FiniteFloat.ofScientific negative (scientificMantissa roundedBytes) (-16 - 1) =
      some ⟨negative, 1023, 6⟩ := by
    cases negative
    · exact positive
    · exact Term.FiniteFloat.ofScientific_neg positive
  rw [encoded]

theorem rounded_binary64_law (cache : Term) :
    «rounded_decimal_converts_to_nearest_binary64:ensures/1» cache = .ok Term.true := by
  unfold «rounded_decimal_converts_to_nearest_binary64:ensures/1»
  change («arithmetic_value/1» (cachedDecimal sourceBytes (-19) false cache) >>= _) = _
  rw [finite_decimal false cache, Lynx.Except.ok_bind]
  change («arithmetic_value/1» (cachedDecimal sourceBytes (-19) true cache) >>= _) = _
  rw [finite_decimal true cache]
  rfl

end Elixir.BeamJQ.DecimalComparisonLawsTest
