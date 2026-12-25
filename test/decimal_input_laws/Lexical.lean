module

public import SourceCache

@[expose] public section

namespace Elixir.BeamJQ.DecimalInputLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Decimal Erlang.erlang
open Elixir.BeamJQ.DecimalComparisonLawsTest
open Lynx.Term.Bitstring

private theorem ascii_digit_bounds {byte : UInt8} (accepted : asciiDigit byte = true) :
    48 ≤ byte ∧ byte ≤ 57 := by
  simpa [asciiDigit, UInt8.le_iff_toNat_le] using accepted

private theorem take_ascii_digits (bytes : List UInt8) :
    DecimalDigits (bytes.takeWhile asciiDigit) := by
  induction bytes with
  | nil => simp [DecimalDigits]
  | cons b rest ih =>
    by_cases digit : asciiDigit b = true
    · intro byte
      simp only [List.takeWhile_cons, digit, ite_true, List.mem_cons]
      rintro (rfl | member)
      · exact ascii_digit_bounds digit
      · exact ih byte member
    · simp [digit, DecimalDigits]

private theorem nonempty_run_decomposes {bytes suffix : List UInt8}
    (scanned : nonemptyDigitTail bytes = some suffix) :
    ∃ digits, bytes = digits ++ suffix ∧ DecimalDigits digits := by
  cases bytes with
  | nil => simp [nonemptyDigitTail] at scanned
  | cons first rest =>
    by_cases digit : asciiDigit first = true
    · simp [nonemptyDigitTail, digit] at scanned
      subst suffix
      refine ⟨first :: rest.takeWhile asciiDigit, by simp, ?_⟩
      intro byte member
      rcases List.mem_cons.mp member with rfl | inside
      · exact ascii_digit_bounds digit
      · exact take_ascii_digits rest byte inside
    · simp [nonemptyDigitTail, digit] at scanned

private def mantissaBytes (whole : List UInt8) (fraction : Option (List UInt8)) : List UInt8 :=
  whole ++ (fraction.map (46 :: ·)).getD []

private theorem mantissa_decomposes {bytes suffix : List UInt8}
    (scanned : mantissaSuffix bytes = some suffix) :
    ∃ whole fraction, bytes = mantissaBytes whole fraction ++ suffix ∧
      DecimalDigits whole ∧ DecimalDigits (fraction.getD []) := by
  cases bytes with
  | nil => simp [mantissaSuffix, nonemptyDigitTail] at scanned
  | cons first rest =>
    by_cases dot : first = 46
    · subst first
      have run : nonemptyDigitTail rest = some suffix := scanned
      obtain ⟨digits, split, valid⟩ := nonempty_run_decomposes run
      refine ⟨[], some digits, ?_, by simp [DecimalDigits], valid⟩
      simp [mantissaBytes, split]
    · by_cases digit : asciiDigit first = true
      · simp [mantissaSuffix, dot, nonemptyDigitTail, digit] at scanned
        let whole := first :: rest.takeWhile asciiDigit
        have valid : DecimalDigits whole := by
          intro byte member
          rcases List.mem_cons.mp member with rfl | inside
          · exact ascii_digit_bounds digit
          · exact take_ascii_digits rest byte inside
        have split : first :: rest = whole ++ rest.dropWhile asciiDigit := by simp [whole]
        cases tail : rest.dropWhile asciiDigit with
        | nil =>
          simp [tail] at scanned
          subst suffix
          exact ⟨whole, none, by simpa [tail, mantissaBytes] using split, valid, by simp [DecimalDigits]⟩
        | cons next after =>
          by_cases point : next = 46
          · subst next
            simp [tail] at scanned
            subst suffix
            refine ⟨whole, some (after.takeWhile asciiDigit), ?_, valid, take_ascii_digits after⟩
            rw [split, tail]
            simp [mantissaBytes, List.append_assoc]
          · have ends : next :: after = suffix := by
              rw [tail] at scanned
              split at scanned
              · rename_i _ matchPoint
                exact (point (List.cons.inj matchPoint).1).elim
              · exact scanned
            refine ⟨whole, none, ?_, valid, by simp [DecimalDigits]⟩
            rw [← ends, split, tail]
            simp [mantissaBytes]
      · simp [mantissaSuffix, dot, digit, nonemptyDigitTail] at scanned

private theorem valid_digits_exclude {bytes : List UInt8} (valid : DecimalDigits bytes)
    (byte : UInt8) (outside : ¬ (48 ≤ byte ∧ byte ≤ 57)) :
    byte ∉ bytes :=
  fun member => outside (valid byte member)

-- The integer shortcut skips both splits and the exponent parser.
theorem integer_literal_parts (bytes : List UInt8)
    (nonempty : unsignedBytes bytes ≠ [])
    (digits : (unsignedBytes bytes).dropWhile asciiDigit = []) :
    decimalSyntax bytes = true ∧
    «parts/1» (decimalBinary bytes) =
      .ok (decimalComponents (unsignedBytes bytes) 0 (negativeSign bytes)) := by
  have valid : DecimalDigits (unsignedBytes bytes) := by
    have partition : (unsignedBytes bytes).takeWhile asciiDigit ++
        (unsignedBytes bytes).dropWhile asciiDigit = unsignedBytes bytes := List.takeWhile_append_dropWhile
    rw [digits, List.append_nil] at partition
    exact partition ▸ take_ascii_digits (unsignedBytes bytes)
  constructor
  · unfold decimalSyntax
    generalize unsignedBytes bytes = unsigned at *
    cases unsigned with
    | nil => contradiction
    | cons first rest =>
      have digit : asciiDigit first = true := by
        simpa [asciiDigit, UInt8.le_iff_toNat_le] using valid first (by simp)
      have dot := valid_digits_exclude valid 46 (by decide)
      simp only [List.mem_cons, not_or] at dot
      simp [digit] at digits
      simp [mantissaSuffix, Ne.symm dot.1, nonemptyDigitTail, digit, digits, powerSyntax]
  · have splitPower := split_preserves_an_exponentless_mantissa (unsignedBytes bytes)
      (valid_digits_exclude valid 101 (by decide)) (valid_digits_exclude valid 69 (by decide))
    have splitPoint := Erlang.binary.split_absent 46 (unsignedBytes bytes)
      (valid_digits_exclude valid 46 (by decide))
    simpa using parts_combine_coefficient_scale_and_sign bytes (unsignedBytes bytes)
      (unsignedBytes bytes) none none 0 splitPower splitPoint (by cbv)

private theorem mantissa_excludes_marker (whole : List UInt8) (fraction : Option (List UInt8))
    (wholeValid : DecimalDigits whole) (fractionValid : DecimalDigits (fraction.getD []))
    (byte : UInt8) (outside : ¬ (48 ≤ byte ∧ byte ≤ 57)) (point : byte ≠ 46) :
    byte ∉ mantissaBytes whole fraction := by
  have wholeAbsent := valid_digits_exclude wholeValid byte outside
  have fractionAbsent := valid_digits_exclude fractionValid byte outside
  cases fraction with
  | none => simpa [mantissaBytes] using wholeAbsent
  | some digits => simpa [mantissaBytes, wholeAbsent, point] using fractionAbsent

private def exponentValue (source : List UInt8) : Int :=
  let trimmed := (unsignedBytes source).dropWhile (· == 48)
  let magnitude : Int := if trimmed.length > 10 then 1999999998 else min (digitValue trimmed) 1999999998
  if negativeSign source then -magnitude else magnitude

private theorem exponent_decodes (source : List UInt8) (valid : DecimalDigits (unsignedBytes source)) :
    «parse_exponent/1» (decimalBinary source) = .ok (.integer (exponentValue source)) := by
  let digits := unsignedBytes source
  let negative := negativeSign source
  have signed : «sign/1» (decimalBinary source) = «sign/1» (withSign negative digits) := by
    rw [sign_produces_unsigned_bytes]
    change Except.ok (Term.tuple #[if negative then Term.true else Term.false, decimalBinary digits]) = _
    cases negative
    · exact (strip_positive_sign digits).symm
    · exact (strip_negative_sign digits).symm
  have same : «parse_exponent/1» (decimalBinary source) = «parse_exponent/1» (withSign negative digits) := by
    unfold «parse_exponent/1»
    rw [signed]
  rw [same]
  change «parse_exponent/1» (withSign negative digits) =
    .ok (.integer (if negative then
      -(if (digits.dropWhile (· == 48)).length > 10 then 1999999998
        else min (digitValue (digits.dropWhile (· == 48)) : Int) 1999999998)
      else if (digits.dropWhile (· == 48)).length > 10 then 1999999998
        else min (digitValue (digits.dropWhile (· == 48)) : Int) 1999999998))
  have validTrimmed : DecimalDigits (digits.dropWhile (· == 48)) :=
    fun b member => valid b ((List.dropWhile_sublist _).subset member)
  generalize trimmed : digits.dropWhile (· == 48) = significant at validTrimmed ⊢
  cases significant with
  | nil =>
    rw [all_zero_exponents_are_zero negative digits trimmed]
    cases negative <;> rfl
  | cons first rest =>
    by_cases long : (first :: rest).length > 10
    · rw [long_exponent_saturates_after_normalization negative digits (by simpa [trimmed] using long)]
      simp only [long, ↓reduceIte]
    · have decoded : «binary_to_integer/1» (decimalBinary (first :: rest)) =
          .ok (.integer (digitValue (first :: rest))) :=
        read_coefficient _ (by simp) validTrimmed
      rw [short_exponent_clamps_the_decoded_value negative digits first rest
        (digitValue (first :: rest)) trimmed (Nat.le_of_not_gt long) decoded]
      simp only [long, ↓reduceIte]

theorem accepted_decimal_has_lexical_decomposition (bytes : List UInt8) (accepted : decimalSyntax bytes = true) :
    ∃ spelling : DecimalSpelling, spelling.bytes = bytes := by
  have grammar := accepted
  unfold decimalSyntax at grammar
  cases scanned : mantissaSuffix (unsignedBytes bytes) with
  | none => simp [scanned] at grammar
  | some suffix =>
    have powerAccepted : powerSyntax suffix = true := by simpa [scanned] using grammar
    obtain ⟨whole, fraction, decomposed, wholeValid, fractionValid⟩ := mantissa_decomposes scanned
    let mantissa := mantissaBytes whole fraction
    have pointSplit : Erlang.binary.«split/2» (decimalBinary mantissa) (decimalBinary [46]) =
        .ok (Term.list (decimalBinary whole :: fraction.toList.map decimalBinary)) := by
      have absent := valid_digits_exclude wholeValid 46 (by decide)
      cases fraction with
      | none => simpa [mantissa, mantissaBytes, decimalBinary] using Erlang.binary.split_absent 46 whole absent
      | some digits => simpa [mantissa, mantissaBytes, decimalBinary] using Erlang.binary.split_first 46 whole digits absent
    have allDigits : DecimalDigits (whole ++ fraction.getD []) := by
      intro digit member
      rcases List.mem_append.mp member with before | after
      · exact wholeValid digit before
      · exact fractionValid digit after
    have lower : 101 ∉ mantissa :=
      mantissa_excludes_marker whole fraction wholeValid fractionValid 101 (by decide) (by decide)
    have upper : 69 ∉ mantissa :=
      mantissa_excludes_marker whole fraction wholeValid fractionValid 69 (by decide) (by decide)
    have makeSpelling (power : Option (List UInt8))
        (split : Erlang.binary.«split/2» (decimalBinary (unsignedBytes bytes)) exponentPatterns =
          .ok (Term.list (decimalBinary mantissa :: power.toList.map decimalBinary)))
        (valid : DecimalDigits (unsignedBytes (power.getD [48]))) :
        ∃ spelling : DecimalSpelling, spelling.bytes = bytes :=
      ⟨⟨bytes, mantissa, whole, fraction, power, exponentValue (power.getD [48]), accepted,
        split, pointSplit, exponent_decodes _ valid, allDigits⟩, rfl⟩
    cases suffix with
    | nil =>
      apply makeSpelling none
      · rw [decomposed]
        simpa only [List.append_nil, mantissa, Option.toList, List.map_nil] using
          split_preserves_an_exponentless_mantissa mantissa lower upper
      · decide
    | cons marker power =>
      have acceptedPower : (marker = 101 ∨ marker = 69) ∧
          nonemptyDigitTail (unsignedBytes power) = some [] := by
        simpa [powerSyntax, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using powerAccepted
      obtain ⟨digits, split, valid⟩ := nonempty_run_decomposes acceptedPower.2
      apply makeSpelling (some power)
      · rw [decomposed]
        exact split_at_first_exponent_marker mantissa power marker lower upper acceptedPower.1
      · simpa [split] using valid

theorem every_accepted_decimal_builds_its_modeled_cache (bytes : List UInt8)
    (accepted : decimalSyntax bytes = true) :
    ∃ spelling : DecimalSpelling, spelling.bytes = bytes ∧
      «parse/1» (decimalBinary bytes) = .ok (parsedValue spelling.result) := by
  obtain ⟨spelling, source⟩ := accepted_decimal_has_lexical_decomposition bytes accepted
  exact ⟨spelling, source, source ▸ parse_fills_modeled_cache spelling⟩

theorem scanner_accepted_decimals_build_their_modeled_cache (bytes : List UInt8)
    (accepted : «decimal_source?/1» (decimalBinary bytes) = .ok Term.true) :
    ∃ spelling : DecimalSpelling, spelling.bytes = bytes ∧
      «parse/1» (decimalBinary bytes) = .ok (parsedValue spelling.result) := by
  apply every_accepted_decimal_builds_its_modeled_cache
  rw [decimal_grammar_matches_the_byte_scanner] at accepted
  cases scanned : decimalSyntax bytes <;> simp_all [Term.true, Term.false]

theorem binary_as_decimal_bytes (source : Term) (binary : «is_binary/1» source = .ok Term.true) :
    ∃ bytes : List UInt8, source = decimalBinary bytes := by
  cases source <;> simp [«is_binary/1», Term.true] at binary
  rename_i bytes bits valid
  obtain ⟨bits, bound⟩ := bits
  cases bits with
  | zero => exact ⟨bytes.data.toList, by simp [decimalBinary]⟩
  | succ bits => simp at binary

theorem scanner_accepted_binary_builds_cache (source : Term)
    (binary : «is_binary/1» source = .ok Term.true)
    (accepted : «decimal_source?/1» source = .ok Term.true) :
    ∃ spelling : DecimalSpelling, source = decimalBinary spelling.bytes ∧
      «parse/1» source = .ok (parsedValue spelling.result) := by
  obtain ⟨bytes, rfl⟩ := binary_as_decimal_bytes source binary
  obtain ⟨spelling, equal, parsed⟩ := scanner_accepted_decimals_build_their_modeled_cache bytes accepted
  exact ⟨spelling, congrArg decimalBinary equal.symm, parsed⟩

end Elixir.BeamJQ.DecimalInputLawsTest
