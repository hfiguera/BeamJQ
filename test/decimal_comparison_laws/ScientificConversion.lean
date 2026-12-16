module

public import ArithmeticBounds
import all Lynx.Modules.Erlang.erlang.Conversions
import all Lynx.Term.FiniteFloat

@[expose] public section

namespace Elixir.BeamJQ.DecimalComparisonLawsTest

open Lynx (Term)
open Lynx.Conversions
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Decimal Erlang.erlang

set_option maxRecDepth 4096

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
