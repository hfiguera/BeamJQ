module

public import SourceCache
import all Lynx.Term.FiniteFloat

@[expose] public section

namespace Elixir.BeamJQ.DecimalInputLawsTest

open Lynx (Term)
open Elixir.BeamJQ.DecimalComparisonLawsTest
open Elixir.BeamJQ.Decimal Erlang.erlang

def halfSpelling : DecimalSpelling where
  bytes := [48, 46, 53]
  mantissa := [48, 46, 53]
  whole := [48]
  fraction := some [53]
  power := none
  exponent := 0
  recognized := by decide
  splitPower := split_preserves_an_exponentless_mantissa _ (by decide) (by decide)
  splitPoint := Erlang.binary.split_first 46 [48] [53] (by decide)
  readExponent := by cbv
  validDigits := by decide

def halfCache : Term.FiniteFloat := ⟨false, 1022, 0⟩

theorem half_source_creates_its_cache :
    «parse/1» (decimalBinary halfSpelling.bytes) =
      .ok (parsedValue (storedDecimal [53] (-1) false (.float halfCache))) := by
  rw [parse_fills_modeled_cache]
  have encoded : Term.FiniteFloat.ofScientific false 50 (-2) = some halfCache := by
    unfold Term.FiniteFloat.ofScientific
    have bits : (Float.Model.ofScientific 50 (-2)).toBits.toNat = 1022 * 2 ^ 52 := by decide +kernel
    exact Lynx.Term.FiniteFloat.ofModel_bits bits (by decide)
  change Except.ok (parsedValue (storedDecimal [53] (-1) false
    (match Term.FiniteFloat.ofScientific false 50 (-2) with
      | some result => .float result
      | none => .atom "positive_infinity"))) = _
  rw [encoded]

def scientificSpelling (negative : Bool) (digit : UInt8) (powerBytes : List UInt8) (exponent : Int)
    (digitBounds : 48 ≤ digit ∧ digit ≤ 57)
    (recognized : decimalSyntax ((if negative then [45] else []) ++ [digit, 101] ++ powerBytes) = true)
    (decoded : «parse_exponent/1» (decimalBinary powerBytes) = .ok (.integer exponent)) : DecimalSpelling where
  bytes := (if negative then [45] else []) ++ [digit, 101] ++ powerBytes
  mantissa := [digit]
  whole := [digit]
  fraction := none
  power := some powerBytes
  exponent := exponent
  recognized := recognized
  splitPower := by
    have lower : digit ≠ 101 := fun equal => (by decide : ¬ (101 : UInt8) ≤ 57) (equal ▸ digitBounds.2)
    have upper : digit ≠ 69 := fun equal => (by decide : ¬ (69 : UInt8) ≤ 57) (equal ▸ digitBounds.2)
    have split := split_at_first_exponent_marker [digit] powerBytes 101
      (by simpa using Ne.symm lower) (by simpa using Ne.symm upper) (Or.inl rfl)
    cases negative
    · have notSign : digit ≠ 45 := fun equal => (by decide : ¬ (48 : UInt8) ≤ 45) (equal ▸ digitBounds.1)
      have notPlus : digit ≠ 43 := fun equal => (by decide : ¬ (48 : UInt8) ≤ 43) (equal ▸ digitBounds.1)
      change Erlang.binary.«split/2» (decimalBinary (unsignedBytes (digit :: 101 :: powerBytes)))
        exponentPatterns = _
      have unsigned : unsignedBytes (digit :: 101 :: powerBytes) = digit :: 101 :: powerBytes := by
        unfold unsignedBytes
        split
        · rename_i _ same
          exact (notPlus (List.cons.inj same).1).elim
        · rename_i _ same
          exact (notSign (List.cons.inj same).1).elim
        · rfl
      rw [unsigned]
      exact split
    · exact split
  splitPoint := Erlang.binary.split_absent 46 [digit] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro equal
    exact (by decide : ¬ (48 : UInt8) ≤ 46) (equal ▸ digitBounds.1))
  readExponent := decoded
  validDigits := by
    intro b member
    have equal : b = digit := by simpa using member
    exact equal ▸ digitBounds

def tinySpelling (negative : Bool) : DecimalSpelling :=
  scientificSpelling negative 49 [45, 49, 48, 48, 48] (-1000) (by decide)
    (by cases negative <;> decide)
    (short_exponent_clamps_the_decoded_value true [49, 48, 48, 48] 49 [48, 48, 48]
      1000 rfl (by decide) (read_coefficient [49, 48, 48, 48] (by simp) (by decide)))

theorem tiny_source_creates_signed_zero_cache (negative : Bool) :
    «parse/1» (decimalBinary (tinySpelling negative).bytes) =
      .ok (parsedValue (storedDecimal [49] (-1000) negative (.float ⟨negative, 0, 0⟩))) := by
  rw [parse_fills_modeled_cache]
  cases negative <;> rfl

def minimumPower : List UInt8 := [45, 49, 49, 52, 55, 52, 56, 51, 54, 52, 55]

def minimumSpelling (roundUp : Bool) : DecimalSpelling :=
  scientificSpelling false (if roundUp then 53 else 52) minimumPower (-1147483647)
    (by cases roundUp <;> decide) (by cases roundUp <;> decide)
    (short_exponent_clamps_the_decoded_value true [49, 49, 52, 55, 52, 56, 51, 54, 52, 55]
      49 [49, 52, 55, 52, 56, 51, 54, 52, 55] 1147483647 rfl (by decide)
      (read_coefficient [49, 49, 52, 55, 52, 56, 51, 54, 52, 55] (by simp) (by decide)))

theorem minimum_source_rounds_then_creates_cache (roundUp : Bool) :
    «parse/1» (decimalBinary (minimumSpelling roundUp).bytes) =
      .ok (parsedValue (storedDecimal [if roundUp then 49 else 48] parserMinExponent
        false (.float ⟨false, 0, 0⟩))) := by
  rw [parse_fills_modeled_cache]
  cases roundUp
  · rfl
  · have digits : digitsAtMinimum [53] 0 = [49] := by
      unfold digitsAtMinimum digitValue
      simp [decimal_text_one]
    have rounded : (minimumSpelling true).result = storedAtScale (digitsAtMinimum [53] 0)
        parserMinExponent false := by rfl
    rw [rounded, digits]
    rfl

end Elixir.BeamJQ.DecimalInputLawsTest
