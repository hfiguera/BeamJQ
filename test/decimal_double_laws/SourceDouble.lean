module

public import DecimalDouble
public import SourceCache

@[expose] public section

namespace Elixir.BeamJQ.DecimalInputLawsTest

open Lynx (Term)
open Elixir.BeamJQ.DecimalComparisonLawsTest
open Elixir.BeamJQ.Number

def digitsBinary64 (digits : List UInt8) (exponent : Int) (negative : Bool) : Except Lynx.Exception Term :=
  match digits.drop 17 with
  | [] => convertedStorage (cacheForDigits digits exponent negative)
  | next :: rest => convertedStorage (storedNumber
      (roundedCoefficient (digits.take 17) next rest) (shiftedExponent exponent rest) negative)

private theorem number_reads_modeled_digits (digits : List UInt8) (exponent : Int) (negative : Bool)
    (valid : DecimalDigits digits) :
    «double/1» (storedDecimal digits exponent negative (cacheForDigits digits exponent negative)) =
      digitsBinary64 digits exponent negative := by
  unfold digitsBinary64
  cases tail : digits.drop 17 with
  | nil =>
    have short : digits.length ≤ 17 := List.drop_eq_nil_iff.mp tail
    exact short_decimal_double_matches_digit_cache digits exponent negative short
  | cons next rest =>
    let kept := digits.take 17
    have split : kept ++ next :: rest = digits := by
      rw [← tail]
      exact List.take_append_drop _ _
    have precision : kept.length = 17 := by
      have length := congrArg List.length tail
      simp only [List.length_drop, List.length_cons] at length
      simp [kept, Nat.min_eq_left (by omega : 17 ≤ digits.length)]
    have keptValid : DecimalDigits kept := fun digit present => valid digit (List.mem_of_mem_take present)
    have converted := long_decimal_double kept next rest exponent negative
      (cacheForDigits digits exponent negative) precision keptValid
    change «double/1» (storedDecimal (kept ++ next :: rest) exponent negative
      (cacheForDigits digits exponent negative)) = _ at converted
    rw [split] at converted
    exact converted

def scaleBinary64 (digits : List UInt8) (exponent : Int) (negative : Bool) : Except Lynx.Exception Term :=
  if digits = [48] then convertedStorage (zeroCache exponent negative)
  else if parserMaxAdjustedExponent < adjustedExponent digits exponent then .ok (signedInfinity negative)
  else digitsBinary64 digits exponent negative

private theorem number_reads_modeled_scale (digits : List UInt8) (exponent : Int) (negative : Bool)
    (valid : DecimalDigits digits) :
    «double/1» (storedAtScale digits exponent negative) = scaleBinary64 digits exponent negative := by
  unfold storedAtScale scaleBinary64
  by_cases zero : digits = [48]
  · simp only [zero, ↓reduceIte]
    rw [show storedDecimal [48] (clampedZeroExponent exponent) negative (zeroCache exponent negative) =
      cachedDecimal [48] (clampedZeroExponent exponent) negative (zeroCache exponent negative) from rfl,
      short_decimal_double _ _ _ _ (by decide)]
    unfold zeroCache
    split
    · exact integer_double 0
    · rw [«double/1».eq_def]; rfl
  · by_cases high : parserMaxAdjustedExponent < adjustedExponent digits exponent
    · simp only [zero, high, ↓reduceIte, decimalInfinity]
      have reads : Elixir.BeamJQ.Decimal.«arithmetic_value/1» (decimalInfinity negative) =
          .ok (signedInfinity negative) := by cases negative <;> cbv
      conv => lhs; rw [«double/1».eq_def]
      change (Elixir.BeamJQ.Decimal.«arithmetic_value/1» (decimalInfinity negative) >>= «double/1») = _
      rw [reads, Lynx.Except.ok_bind, «double/1».eq_def]
      cases negative <;> rfl
    · simpa only [zero, high, ↓reduceIte] using number_reads_modeled_digits digits exponent negative valid

def parserBinary64 (digits : List UInt8) (exponent : Int) (negative : Bool) : Except Lynx.Exception Term :=
  if digits = [48] ∨ parserMaxAdjustedExponent < adjustedExponent digits exponent then
    scaleBinary64 digits exponent negative
  else if exponent < parserMinExponent then
    scaleBinary64 (digitsAtMinimum digits (digits.length + exponent - parserMinExponent))
      parserMinExponent negative
  else scaleBinary64 digits exponent negative

def DecimalSpelling.binary64 (source : DecimalSpelling) : Except Lynx.Exception Term :=
  parserBinary64 source.digits source.scale (negativeSign source.bytes)

theorem DecimalSpelling.double_eq_model (source : DecimalSpelling) :
    «double/1» source.result = source.binary64 := by
  have valid : DecimalDigits source.digits := (significant_digits_valid _ source.validDigits).2
  unfold DecimalSpelling.result DecimalSpelling.binary64 parserStorage parserBinary64
  split
  · exact number_reads_modeled_scale _ _ _ valid
  · split
    · rename_i below
      have discarded : (source.digits.length : Int) + source.scale - parserMinExponent <
          source.digits.length := by omega
      exact number_reads_modeled_scale _ _ _
        (parser_rounds_to_minimum_scale _ _ valid discarded).2.2
    · exact number_reads_modeled_scale _ _ _ valid

end Elixir.BeamJQ.DecimalInputLawsTest
