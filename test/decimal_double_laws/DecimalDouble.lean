module

public import ExactConversion
public import Elixir.BeamJQ.Number

@[expose] public section

namespace Elixir.BeamJQ.DecimalComparisonLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Number Erlang.erlang

-- A rounded coefficient with a zero shifted exponent enters Number.double as an integer.
def integerBinary64 (value : Int) : Except Lynx.Exception Term :=
  let maximum : Term.FiniteFloat := ⟨false, 2046, 4503599627370495⟩
  let minimum : Term.FiniteFloat := ⟨true, 2046, 4503599627370495⟩
  if maximum.toRat < (value : Rat) then .ok (.atom "positive_infinity")
  else if (value : Rat) < minimum.toRat then .ok (.atom "negative_infinity")
  else «float/1» (.integer value)

private theorem integer_float_order (value : Int) (other : Term.FiniteFloat) :
    Term.compare ((Term.integer value).fuel (.float other)) (.integer value) (.float other) =
      compareOfLessAndEq (value : Rat) other.toRat := by
  rw [Term.compare_step]
  rfl

theorem integer_double (value : Int) :
    «double/1» (.integer value) = integerBinary64 value := by
  have greater (bound : Term.FiniteFloat) :
      «>/2» (.integer value) (.float bound) =
        .ok (if bound.toRat < (value : Rat) then Term.true else Term.false) := by
    rw [«>/2», integer_float_order]
    by_cases below : (value : Rat) < bound.toRat
    · simp [compareOfLessAndEq, below, Rat.not_lt.mpr (Rat.le_of_lt below)]
    · by_cases same : (value : Rat) = bound.toRat
      · simp [compareOfLessAndEq, same]
      · have above := Rat.lt_of_le_of_ne (Rat.not_lt.mp below) (Ne.symm same)
        simp [compareOfLessAndEq, below, same, above]
  have less (bound : Term.FiniteFloat) :
      «</2» (.integer value) (.float bound) =
        .ok (if (value : Rat) < bound.toRat then Term.true else Term.false) := by
    rw [«</2», integer_float_order]
    by_cases below : (value : Rat) < bound.toRat <;> by_cases same : (value : Rat) = bound.toRat <;>
      simp [compareOfLessAndEq, below, same]
  conv => lhs; rw [«double/1».eq_def]
  simp [Term.isMember, greater, less, integerBinary64, Term.true, Term.false]
  split <;> simp_all <;> split <;> simp_all <;> rfl

def convertedStorage (stored : Term) : Except Lynx.Exception Term :=
  match stored with
  | .integer value => integerBinary64 value
  | value => .ok value

theorem digit_cache_double (digits : List UInt8) (exponent : Int) (negative : Bool) :
    «double/1» (cacheForDigits digits exponent negative) =
      convertedStorage (cacheForDigits digits exponent negative) := by
  by_cases zero : exponent = 0
  · simp only [cacheForDigits, zero, ite_true, convertedStorage]
    exact integer_double _
  · by_cases high : digits.length + exponent - 1 > 308
    · simp only [cacheForDigits, zero, ite_false, high, ite_true]
      cases negative <;> rw [«double/1».eq_def] <;> rfl
    · by_cases low : digits.length + exponent - 1 < -324
      · simp only [cacheForDigits, zero, ite_false, high, low, ite_true]
        rw [«double/1».eq_def]; rfl
      · simp only [cacheForDigits, zero, ite_false, high, low]
        split
        · rw [«double/1».eq_def]; rfl
        · cases negative <;> rw [«double/1».eq_def] <;> rfl

theorem stored_double (mantissa : Nat) (exponent : Int) (negative : Bool) :
    «double/1» (storedNumber mantissa exponent negative) =
      convertedStorage (storedNumber mantissa exponent negative) :=
  digit_cache_double (decimalText mantissa) exponent negative

theorem long_decimal_double (kept : List UInt8) (next : UInt8) (remaining : List UInt8)
    (exponent : Int) (negative : Bool) (cache : Term)
    (precision : kept.length = 17) (valid : DecimalDigits kept) :
    «double/1» (cachedDecimal (kept ++ next :: remaining) exponent negative cache) =
      convertedStorage (storedNumber (roundedCoefficient kept next remaining)
        (shiftedExponent exponent remaining) negative) := by
  conv => lhs; rw [«double/1».eq_def]
  change (Elixir.BeamJQ.Decimal.«arithmetic_value/1» (cachedDecimal (kept ++ next :: remaining)
    exponent negative cache) >>= «double/1») = _
  rw [long_decimal_conversion _ _ _ _ _ _ precision valid, Lynx.Except.ok_bind, stored_double]

theorem short_decimal_double (digits : List UInt8) (exponent : Int) (negative : Bool) (cache : Term)
    (short : digits.length ≤ 17) :
    «double/1» (cachedDecimal digits exponent negative cache) = «double/1» cache := by
  conv => lhs; rw [«double/1».eq_def]
  change (Elixir.BeamJQ.Decimal.«arithmetic_value/1» (cachedDecimal digits exponent negative cache)
    >>= «double/1») = _
  rw [short_decimal_uses_cache _ _ _ _ short, Lynx.Except.ok_bind]

theorem short_decimal_double_matches_digit_cache (digits : List UInt8) (exponent : Int) (negative : Bool)
    (short : digits.length ≤ 17) :
    «double/1» (cachedDecimal digits exponent negative (cacheForDigits digits exponent negative)) =
      convertedStorage (cacheForDigits digits exponent negative) := by
  rw [short_decimal_double _ _ _ _ short, digit_cache_double]

structure LongDecimal where
  kept : List UInt8
  next : UInt8
  remaining : List UInt8
  exponent : Int
  negative : Bool
  cache : Term
  precision : kept.length = 17
  valid : DecimalDigits kept

def LongDecimal.encode (value : LongDecimal) : Term :=
  cachedDecimal (value.kept ++ value.next :: value.remaining) value.exponent value.negative value.cache

def LongDecimal.binary64 (value : LongDecimal) : Except Lynx.Exception Term :=
  convertedStorage (storedNumber (roundedCoefficient value.kept value.next value.remaining)
    (shiftedExponent value.exponent value.remaining) value.negative)

theorem LongDecimal.double_eq_model (value : LongDecimal) :
    «double/1» value.encode = value.binary64 :=
  long_decimal_double _ _ _ _ _ _ value.precision value.valid

end Elixir.BeamJQ.DecimalComparisonLawsTest
