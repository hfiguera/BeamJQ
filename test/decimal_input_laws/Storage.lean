module

public import Parts

@[expose] public section

namespace Elixir.BeamJQ.DecimalInputLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Decimal
open Erlang.erlang

def decimalSign (negative : Bool) : Term := if negative then Term.true else Term.false
def storageInput (digits : List UInt8) (exponent : Int) (negative : Bool) : Term :=
  .tuple #[decimalBinary digits, .integer exponent, decimalSign negative]

def storedDecimal (digits : List UInt8) (exponent : Int) (negative : Bool) (cache : Term) : Term :=
  .tuple #[.atom "decimal", decimalBinary digits, .integer exponent, decimalSign negative, cache]

private theorem integer_min (a b : Int) :
    «min/2» (.integer a) (.integer b) = .ok (.integer (min a b)) := by
  simp only [«min/2», Term.compare_integers, Int.isLE_compare, Int.min_def]
  split <;> rfl

private theorem integer_max (a b : Int) :
    «max/2» (.integer a) (.integer b) = .ok (.integer (max a b)) := by
  simp only [«max/2», Term.compare_integers, Int.isGE_compare, Int.max_def]
  by_cases bound : a ≤ b <;> simp [bound] <;> omega

def clampedZeroExponent (exponent : Int) : Int := max (-1147483646) (min exponent 999999999)

theorem parsed_zero_clamps_scale_and_preserves_sign (exponent : Int) (negative : Bool) :
    «parsed_decimal/1» (storageInput [48] exponent negative) =
      .ok (storedDecimal [48] (clampedZeroExponent exponent) negative
        (if exponent = 0 ∧ negative = false then .integer 0 else .float ⟨negative, 0, 0⟩)) := by
  rw [«parsed_decimal/1».eq_def]
  change «store_zero/2» (.integer exponent) (decimalSign negative) = _
  unfold «store_zero/2»
  by_cases zero : exponent = 0
  · subst exponent
    cases negative <;> rfl
  · cases negative
    · simp only [decimalSign, Term.false, clampedZeroExponent]
      split
      · rename_i impossible _
        exact (zero (Term.integer.inj impossible)).elim
      · simp [integer_min, integer_max, «signed_zero/1», zero, storedDecimal, decimalSign, Term.false, decimalBinary]
    · simp [decimalSign, Term.true, clampedZeroExponent, integer_min, integer_max, «signed_zero/1», storedDecimal, decimalBinary]

theorem parser_rounding_with_no_retained_digits (first : UInt8) (rest : List UInt8) :
    «round_coefficient/2» (decimalBinary (first :: rest)) (.integer 0) =
      .ok (decimalBinary [if 53 ≤ first.toNat then 49 else 48]) := by
  have above : (53 : Int) ≤ (first.toNat : Int) ↔ 53 ≤ first.toNat := Int.ofNat_le
  simp only [«round_coefficient/2», decimal_first_byte, extract, decimal_binary_tail]
  by_cases atLeastHalf : 53 ≤ first.toNat <;>
    simp [above, atLeastHalf, Term.true, Term.false, decimalBinary]

theorem parser_rounding_before_the_first_digit (digits : Term) (keep : Int) (negative : keep < 0) :
    «round_coefficient/2» digits (.integer keep) = .ok (decimalBinary [48]) := by
  simp [«round_coefficient/2», negative, Term.true, decimalBinary]

set_option maxRecDepth 4096 in
theorem decimal_storage_examples : «decimal_storage_clamps_exponents_and_rounds_at_the_minimum:ensures/0» =
    .ok Term.true := by
  unfold «decimal_storage_clamps_exponents_and_rounds_at_the_minimum:ensures/0»
  have zero := parsed_zero_clamps_scale_and_preserves_sign 1000000000 true
  have inf : «parsed_decimal/1» (storageInput [49] 1000000000 false) =
      .ok (.tuple #[.atom "decimal", .atom "infinity", .integer 0, Term.false, .atom "positive_infinity"]) := by
    rw [«parsed_decimal/1».eq_def]
    rfl
  have below : «parsed_decimal/1» (storageInput [52] (-1147483647) true) =
      .ok (storedDecimal [48] (-1147483646) true (.float ⟨true, 0, 0⟩)) := by
    rw [«parsed_decimal/1».eq_def]
    cbv
  have halfway : «parsed_decimal/1» (storageInput [53] (-1147483647) false) =
      .ok (storedDecimal [49] (-1147483646) false (.float ⟨false, 0, 0⟩)) := by
    rw [«parsed_decimal/1».eq_def]
    cbv
  change (do
    let a ← «parsed_decimal/1» (storageInput [48] 1000000000 true)
    let b ← «parsed_decimal/1» (storageInput [49] 1000000000 false)
    let c ← «parsed_decimal/1» (storageInput [52] (-1147483647) true)
    let d ← «parsed_decimal/1» (storageInput [53] (-1147483647) false)
    «=:=/2» (.tuple #[a, b, c, d]) _) = _
  simp only [zero, inf, below, halfway, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

end Elixir.BeamJQ.DecimalInputLawsTest
