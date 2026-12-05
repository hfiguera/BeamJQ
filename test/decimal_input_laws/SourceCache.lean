module

public import Parts
public import Storage
public import ExactConversion

@[expose] public section

namespace Elixir.BeamJQ.DecimalInputLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.DecimalComparisonLawsTest
open Elixir.BeamJQ.Decimal Erlang.erlang

set_option maxRecDepth 4096

def parserMinExponent : Int := -1147483646
def parserMaxAdjustedExponent : Int := 999999999

theorem decimalBinary_injective : Function.Injective decimalBinary := by
  intro left right equal
  have bytes := (Term.bitstring.inj equal).1
  have list := congrArg (fun value : ByteArray => value.data.toList) bytes
  simpa using list

def signedInfinity (negative : Bool) : Term :=
  .atom (if negative then "negative_infinity" else "positive_infinity")

def decimalInfinity (negative : Bool) : Term :=
  .tuple #[.atom "decimal", .atom "infinity", .integer 0, decimalSign negative, signedInfinity negative]

def zeroCache (exponent : Int) (negative : Bool) : Term :=
  if exponent = 0 ∧ negative = false then .integer 0 else .float ⟨negative, 0, 0⟩

def adjustedExponent (digits : List UInt8) (exponent : Int) : Int := exponent + digits.length - 1

def storedAtScale (digits : List UInt8) (exponent : Int) (negative : Bool) : Term :=
  if digits = [48] then
    storedDecimal [48] (clampedZeroExponent exponent) negative (zeroCache exponent negative)
  else if parserMaxAdjustedExponent < adjustedExponent digits exponent then decimalInfinity negative
  else storedDecimal digits exponent negative (cacheForDigits digits exponent negative)

theorem parsed_nonzero_storage_branch (digits : List UInt8) (exponent : Int) (negative : Bool)
    (nonzero : digits ≠ [48]) :
    «parsed_decimal/1» (storageInput digits exponent negative) =
      if parserMaxAdjustedExponent < adjustedExponent digits exponent then .ok (decimalInfinity negative)
      else if exponent < parserMinExponent then
        («round_coefficient/2» (decimalBinary digits)
          (.integer (digits.length + exponent - parserMinExponent)) >>= fun rounded =>
            «parsed_decimal/1» (.tuple #[rounded, .integer parserMinExponent, decimalSign negative]))
      else («storage_value/3» (decimalBinary digits) (.integer exponent) (decimalSign negative) >>=
        fun cache => Except.ok (storedDecimal digits exponent negative cache)) := by
  unfold storageInput
  rw [«parsed_decimal/1».eq_def]
  split
  · rename_i e n same
    have wrong : digits = [48] := by
      apply decimalBinary_injective
      have matched := congrArg («element/2» (.integer 1)) same
      exact Except.ok.inj matched
    exact (nonzero wrong).elim
  · have count : «byte_size/1» (decimalBinary digits) = .ok (.integer digits.length) :=
      coefficient_bytes digits
    by_cases large : 999999999 < exponent + (digits.length : Int) - 1
    · simp [parserMaxAdjustedExponent, adjustedExponent, large, count, «+/2_integers», «-/2_integers»,
        «>/2_integers», Term.true, «infinity/1»,
        «infinity_value/1», decimalInfinity, decimalSign, signedInfinity]
      cases negative <;> rfl
    · by_cases small : exponent < -1147483646 <;>
        simp [parserMaxAdjustedExponent, parserMinExponent, adjustedExponent, large, small, count,
          «+/2_integers», «-/2_integers», «>/2_integers», «</2_integers»,
          Term.true, Term.false, storedDecimal]

theorem parsed_at_supported_scale (digits : List UInt8) (exponent : Int) (negative : Bool)
    (nonempty : digits ≠ []) (valid : DecimalDigits digits) (minimum : parserMinExponent ≤ exponent) :
    «parsed_decimal/1» (storageInput digits exponent negative) = .ok (storedAtScale digits exponent negative) := by
  by_cases zero : digits = [48]
  · subst digits
    simpa only [storedAtScale, ↓reduceIte, zeroCache] using parsed_zero_clamps_scale_and_preserves_sign exponent negative
  rw [parsed_nonzero_storage_branch _ _ _ zero]
  have cached : «storage_value/3» (decimalBinary digits) (.integer exponent) (decimalSign negative) =
      .ok (cacheForDigits digits exponent negative) := stores_digit_number digits exponent negative nonempty valid
  have notBelow : ¬ exponent < parserMinExponent := Int.not_lt.mpr minimum
  by_cases large : parserMaxAdjustedExponent < adjustedExponent digits exponent <;> simp [storedAtScale, zero, large, notBelow, cached]

def digitsAtMinimum (digits : List UInt8) (keep : Int) : List UInt8 :=
  if keep < 0 then [48]
  else match digits.drop keep.toNat with
    | [] => [48]
    | next :: _ =>
      if 53 ≤ next.toNat then decimalText (digitValue (digits.take keep.toNat) + 1)
      else if keep = 0 then [48] else digits.take keep.toNat

private theorem rounding_keeps_prefix (kept : List UInt8) (next : UInt8) (rest : List UInt8)
    (nonempty : kept ≠ []) (valid : DecimalDigits kept) :
    «round_coefficient/2» (decimalBinary (kept ++ next :: rest)) (.integer kept.length) =
      .ok (decimalBinary (if 53 ≤ next.toNat then decimalText (digitValue kept + 1) else kept)) := by
  have splitDigits := captures_prefix kept (next :: rest)
  obtain ⟨k, count⟩ : ∃ k, kept.length = k + 1 := by
    have positive : 0 < kept.length := List.length_pos_iff.mpr nonempty
    exact ⟨kept.length - 1, by omega⟩
  rw [count] at splitDigits ⊢
  have byte : matchInteger (decimalBinary (next :: rest)) (.integer 8) 1 false false =
      some (.integer next.toNat, decimalBinary rest) := decimal_first_byte next rest
  have read : «binary_to_integer/1» (decimalBinary kept) = .ok (.integer (digitValue kept)) :=
    read_coefficient kept nonempty valid
  have encoded : «integer_to_binary/1» (.integer ((digitValue kept : Int) + 1)) =
      .ok (decimalBinary (decimalText (digitValue kept + 1))) := by
    have result : «integer_to_binary/1» (.integer ((digitValue kept + 1 : Nat) : Int)) =
        .ok (decimalBinary (decimalText (digitValue kept + 1))) := encode_natural _
    simpa using result
  let keep := Int.ofNat (Nat.succ k)
  change «round_coefficient/2» (decimalBinary (kept ++ next :: rest)) (.integer keep) = _
  unfold «round_coefficient/2»
  have guard : «</2» (.integer keep) (.integer 0) = .ok Term.false := by
    simp [«</2_integers», keep, Term.false]; omega
  dsimp only
  rw [guard, Lynx.Except.guard_ok]
  have captured : matchBinary (decimalBinary (kept ++ next :: rest)) (.integer keep) 8 =
      some (decimalBinary kept, decimalBinary (next :: rest)) := splitDigits
  change extract (matchBinary (decimalBinary (kept ++ next :: rest)) (.integer keep) 8) _ _ = _
  rw [captured]
  simp only [extract]
  rw [byte]
  have threshold : ((53 : Int) ≤ (next.toNat : Int)) ↔ 53 ≤ next.toNat := Int.ofNat_le
  by_cases roundUp : 53 ≤ next.toNat <;>
    simp [decimal_binary_tail, read, encoded,
      «>=/2_integers», «+/2_integers», threshold, roundUp, Term.true, Term.false]

theorem parser_rounds_to_minimum_scale (digits : List UInt8) (keep : Int)
    (valid : DecimalDigits digits) (discarded : keep < (digits.length : Int)) :
    «round_coefficient/2» (decimalBinary digits) (.integer keep) = .ok (decimalBinary (digitsAtMinimum digits keep)) ∧
      digitsAtMinimum digits keep ≠ [] ∧ DecimalDigits (digitsAtMinimum digits keep) := by
  by_cases negative : keep < 0
  · rw [parser_rounding_before_the_first_digit _ _ negative]
    simp [digitsAtMinimum, negative, DecimalDigits]
  · have keepInt : (keep.toNat : Int) = keep := Int.toNat_of_nonneg (Int.not_lt.mp negative)
    have bound : keep.toNat < digits.length := by omega
    let kept := digits.take keep.toNat
    let rest := digits.drop (keep.toNat + 1)
    let next := digits[keep.toNat]
    have suffix : digits.drop keep.toNat = next :: rest := List.drop_eq_getElem_cons bound
    have split : digits = kept ++ next :: rest := by
      rw [← suffix]
      exact (List.take_append_drop _ _).symm
    have digitsValid : DecimalDigits kept := fun digit present => valid digit (List.mem_of_mem_take present)
    have count : kept.length = keep.toNat := by simp [kept, Nat.min_eq_left (Nat.le_of_lt bound)]
    by_cases zero : keep = 0
    · subst keep
      have source : digits = next :: rest := by simpa using suffix
      have rounded := parser_rounding_with_no_retained_digits next rest
      rw [← source] at rounded
      have model : digitsAtMinimum digits 0 = [if 53 ≤ next.toNat then 49 else 48] := by
        unfold digitsAtMinimum
        simp only [Int.lt_irrefl, ite_false, Int.toNat_zero, List.drop_zero, List.take_zero, ite_true]
        conv => lhs; rw [source]
        by_cases half : 53 ≤ next.toNat
        · change (if 53 ≤ next.toNat then decimalText 1 else [48]) = _
          simp [half, decimal_text_one]
        · simp [half]
      rw [model, rounded]
      by_cases half : 53 ≤ next.toNat <;> simp [half, DecimalDigits]
    · have someKept : kept ≠ [] := by
        intro empty
        rw [empty, List.length_nil] at count
        omega
      have rounded := rounding_keeps_prefix kept next rest someKept digitsValid
      rw [← split, count, keepInt] at rounded
      by_cases half : 53 ≤ next.toNat
      · simpa [digitsAtMinimum, negative, suffix, half, kept] using
          And.intro rounded (And.intro (decimal_text_nonempty (digitValue kept + 1))
            (decimal_text_valid (digitValue kept + 1)))
      · simpa [digitsAtMinimum, negative, suffix, half, zero, kept] using
          And.intro rounded (And.intro someKept digitsValid)

def parserStorage (digits : List UInt8) (exponent : Int) (negative : Bool) : Term :=
  if digits = [48] ∨ parserMaxAdjustedExponent < adjustedExponent digits exponent then
    storedAtScale digits exponent negative
  else if exponent < parserMinExponent then
    storedAtScale (digitsAtMinimum digits (digits.length + exponent - parserMinExponent))
      parserMinExponent negative
  else storedAtScale digits exponent negative

theorem parsed_decimal_uses_modeled_cache (digits : List UInt8) (exponent : Int) (negative : Bool)
    (nonempty : digits ≠ []) (valid : DecimalDigits digits) :
    «parsed_decimal/1» (storageInput digits exponent negative) = .ok (parserStorage digits exponent negative) := by
  by_cases zero : digits = [48]
  · subst digits
    simp only [parserStorage, true_or, ↓reduceIte, storedAtScale, zeroCache]
    exact parsed_zero_clamps_scale_and_preserves_sign exponent negative
  by_cases large : parserMaxAdjustedExponent < adjustedExponent digits exponent
  · rw [parsed_nonzero_storage_branch _ _ _ zero]
    simp [parserStorage, storedAtScale, zero, large]
  · by_cases small : exponent < parserMinExponent
    · let keep := (digits.length : Int) + exponent - parserMinExponent
      have discarded : keep < (digits.length : Int) := by unfold keep; omega
      obtain ⟨rounded, remaining, digitsValid⟩ := parser_rounds_to_minimum_scale digits keep valid discarded
      rw [parsed_nonzero_storage_branch _ _ _ zero]
      simp only [large, ↓reduceIte, small, parserStorage, zero, or_self, keep, rounded,
        Lynx.Except.ok_bind]
      exact parsed_at_supported_scale _ _ _ remaining digitsValid (Int.le_refl _)
    · rw [parsed_at_supported_scale _ _ _ nonempty valid (Int.not_lt.mp small)]
      simp [parserStorage, zero, large, small]

def significantDigits (digits : List UInt8) : List UInt8 :=
  match digits.dropWhile (· == 48) with
  | [] => [48]
  | nonzero => nonzero

theorem significant_digits_valid (digits : List UInt8) (valid : DecimalDigits digits) :
    (significantDigits digits ≠ []) ∧ DecimalDigits (significantDigits digits) := by
  unfold significantDigits
  cases suffix : digits.dropWhile (· == 48) with
  | nil => simp [DecimalDigits]
  | cons first rest =>
    refine ⟨by simp, fun digit member => valid digit ?_⟩
    apply (List.dropWhile_sublist (fun b : UInt8 => b == 48)).subset
    rw [suffix]
    exact member

-- A spelling records the independently described lexical pieces of a valid decimal.
-- The split and exponent equations can be discharged by the byte grammar lemmas.
structure DecimalSpelling where
  bytes : List UInt8
  mantissa : List UInt8
  whole : List UInt8
  fraction : Option (List UInt8)
  power : Option (List UInt8)
  exponent : Int
  recognized : decimalSyntax bytes = true
  splitPower : Erlang.binary.«split/2» (decimalBinary (unsignedBytes bytes)) exponentPatterns =
    .ok (Term.list (decimalBinary mantissa :: power.toList.map decimalBinary))
  splitPoint : Erlang.binary.«split/2» (decimalBinary mantissa) (decimalBinary [46]) =
    .ok (Term.list (decimalBinary whole :: fraction.toList.map decimalBinary))
  readExponent : «parse_exponent/1» (decimalBinary (power.getD [48])) = .ok (.integer exponent)
  validDigits : DecimalDigits (whole ++ fraction.getD [])

def DecimalSpelling.digits (source : DecimalSpelling) : List UInt8 :=
  significantDigits (source.whole ++ source.fraction.getD [])

def DecimalSpelling.scale (source : DecimalSpelling) : Int :=
  source.exponent - (source.fraction.getD []).length

def DecimalSpelling.result (source : DecimalSpelling) : Term :=
  parserStorage source.digits source.scale (negativeSign source.bytes)

def parsedValue (value : Term) : Term := .tuple #[.atom "ok", value]

def decimalRepresentation (digits scale sign cache : Term) : Term :=
  .tuple #[.atom "decimal", digits, scale, sign, cache]

theorem stored_at_scale_has_decimal_shape (digits : List UInt8) (scale : Int) (negative : Bool) :
    ∃ coefficient exponent sign cache, storedAtScale digits scale negative =
      decimalRepresentation coefficient exponent sign cache := by
  unfold storedAtScale
  split
  · exact ⟨_, _, _, _, rfl⟩
  · split <;> exact ⟨_, _, _, _, rfl⟩

theorem DecimalSpelling.result_has_decimal_shape (source : DecimalSpelling) :
    ∃ coefficient exponent sign cache, source.result =
      decimalRepresentation coefficient exponent sign cache := by
  unfold result parserStorage
  split
  · apply stored_at_scale_has_decimal_shape
  · split <;> apply stored_at_scale_has_decimal_shape

theorem parse_fills_modeled_cache (source : DecimalSpelling) :
    «parse/1» (decimalBinary source.bytes) = .ok (parsedValue source.result) := by
  have pieces := parts_combine_coefficient_scale_and_sign source.bytes source.mantissa source.whole
    source.fraction source.power source.exponent source.splitPower source.splitPoint source.readExponent
  change «parts/1» (decimalBinary source.bytes) =
    .ok (storageInput source.digits source.scale (negativeSign source.bytes)) at pieces
  obtain ⟨nonempty, valid⟩ := significant_digits_valid _ source.validDigits
  unfold «parse/1»
  change («decimal_source?/1» (decimalBinary source.bytes) >>= _) = _
  rw [decimal_grammar_matches_the_byte_scanner, source.recognized, Lynx.Except.ok_bind]
  change («parts/1» (decimalBinary source.bytes) >>= _) = _
  rw [pieces, Lynx.Except.ok_bind]
  change («parsed_decimal/1» (storageInput source.digits source.scale (negativeSign source.bytes)) >>= _) = _
  have cached : «parsed_decimal/1» (storageInput source.digits source.scale (negativeSign source.bytes)) =
      .ok source.result := parsed_decimal_uses_modeled_cache _ _ _ nonempty valid
  rw [cached, Lynx.Except.ok_bind]
  rfl

end Elixir.BeamJQ.DecimalInputLawsTest
