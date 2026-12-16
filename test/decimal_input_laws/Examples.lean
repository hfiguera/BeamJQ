module

public import Elixir.BeamJQ.DecimalInputLawsTest
public import Lexical
public import Special
public import Storage
public import SourceExamples

@[expose] public section

namespace Elixir.BeamJQ.DecimalInputLawsTest

open Lynx (Term)
open Erlang.erlang Elixir.BeamJQ.Decimal

theorem parser_follows_numeric_or_special_grammar (bytes : List UInt8) :
    (∃ spelling : DecimalSpelling, spelling.bytes = bytes ∧
        «parse/1» (decimalBinary bytes) = .ok (parsedValue spelling.result)) ∨
      decimalSyntax bytes = false ∧ «parse/1» (decimalBinary bytes) = .ok (specialSyntax bytes) := by
  cases accepted : decimalSyntax bytes
  · exact .inr ⟨rfl, nondecimal_binaries_follow_the_special_grammar bytes accepted⟩
  · exact .inl (every_accepted_decimal_builds_its_modeled_cache bytes accepted)

theorem scanner_acceptance_gives_a_decimal_law (source : Term)
    (required : «scanner_acceptance_gives_a_decimal:requires/1» source = .ok Term.true) :
    «scanner_acceptance_gives_a_decimal:ensures/1» source = .ok Term.true := by
  unfold «scanner_acceptance_gives_a_decimal:requires/1» at required
  obtain ⟨binary, accepted⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp required
  obtain ⟨spelling, _, parsed⟩ := scanner_accepted_binary_builds_cache source binary accepted
  obtain ⟨coefficient, exponent, sign, cache, representation⟩ := spelling.result_has_decimal_shape
  unfold «scanner_acceptance_gives_a_decimal:ensures/1»
  rw [parsed, representation]
  rfl

set_option maxRecDepth 4000 in
theorem normalization_examples (neg : Bool) : «exponent_drops_leading_zeros_before_saturating:ensures/1» (if neg then Term.true else Term.false) = .ok Term.true := by
  unfold «exponent_drops_leading_zeros_before_saturating:ensures/1»
  cases neg
  · change (do
      let a ← «parse_exponent/1» (decimalBinary [43, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48])
      let b ← «parse_exponent/1» (decimalBinary [43, 49, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48])
      let c ← «parse_exponent/1» (decimalBinary [45, 49, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48])
      «=:=/2» (.tuple #[a, b, c]) (.tuple #[.integer 0, .integer 1999999998, .integer (-1999999998)])) = _
    simp only [«parse_exponent/1», strip_positive_sign, strip_negative_sign, Term.true, Term.false,
      Lynx.Except.ok_bind, strip_leading_zeros_preserves_the_remaining_bytes]
    cbv
  · change (do
      let a ← «parse_exponent/1» (decimalBinary [45, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48])
      let b ← «parse_exponent/1» (decimalBinary [43, 49, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48])
      let c ← «parse_exponent/1» (decimalBinary [45, 49, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48])
      «=:=/2» (.tuple #[a, b, c]) (.tuple #[.integer 0, .integer 1999999998, .integer (-1999999998)])) = _
    simp only [«parse_exponent/1», strip_positive_sign, strip_negative_sign, Term.true, Term.false,
      Lynx.Except.ok_bind, strip_leading_zeros_preserves_the_remaining_bytes]
    cbv

open Lynx.Term.Bitstring in
theorem coefficient_examples (digits : Term)
    (typed : «coefficient_preserves_significant_digits_and_trailing_zeros:requires/1» digits = .ok Term.true) :
    «coefficient_preserves_significant_digits_and_trailing_zeros:ensures/1» digits = .ok Term.true := by
  unfold «coefficient_preserves_significant_digits_and_trailing_zeros:ensures/1»
  change («coefficient/1» (decimalBinary [48, 48, 49, 50, 51, 48, 48]) >>= _) = _
  rw [normalize_coefficient_preserves_the_significant_digits, Lynx.Except.ok_bind]
  change («coefficient/1» (decimalBinary [48, 48, 48, 48]) >>= _) = _
  rw [normalize_coefficient_preserves_the_significant_digits, Lynx.Except.ok_bind]
  apply (Lynx.Except.andAlso_eq_true _ _ _).mpr
  constructor
  · exact «=:=/2_self» _
  · cases digits <;> simp [«coefficient_preserves_significant_digits_and_trailing_zeros:requires/1», Erlang.erlang.«is_binary/1», Lynx.Term.true, Lynx.Term.false] at typed
    rename_i bytes bits valid
    by_cases aligned : bits = 0
    case neg => simp [aligned] at typed
    subst bits
    obtain ⟨data⟩ := bytes
    have mark : integerSegment (.integer 48) (.integer 8) 1 false = .ok (decimalBinary [48]) := rfl
    have joined := append_bytes [48] data.toList
    simp [decimalBinary] at joined mark
    simp only [mark, binarySegment_aligned, Except.bind, joined, Lynx.Except.ok_bind]
    change (do
      let a ← «coefficient/1» (decimalBinary (48 :: data.toList))
      let b ← «coefficient/1» (decimalBinary data.toList)
      «=:=/2» a b) = _
    simp only [normalize_coefficient_preserves_the_significant_digits, Lynx.Except.ok_bind]
    exact «=:=/2_self» _

theorem decimal_syntax_examples (upper : Bool) : «decimal_grammar_requires_mantissa_digits_and_complete_exponents:ensures/1» (if upper then Term.true else Term.false) =
    .ok Term.true := by
  unfold «decimal_grammar_requires_mantissa_digits_and_complete_exponents:ensures/1»
  cases upper
  · change («decimal_source?/1» (decimalBinary [43, 46, 53, 69, 45, 48, 49]) >>= _) = _
    rw [decimal_grammar_matches_the_byte_scanner, Lynx.Except.ok_bind]
    change («decimal_source?/1» (decimalBinary [49, 50, 46, 101, 43, 50]) >>= _) = _
    rw [decimal_grammar_matches_the_byte_scanner, Lynx.Except.ok_bind]
    change («decimal_source?/1» (decimalBinary [49, 101, 43]) >>= _) = _
    rw [decimal_grammar_matches_the_byte_scanner, Lynx.Except.ok_bind]
    change («decimal_source?/1» (decimalBinary [46, 101, 50]) >>= _) = _
    rw [decimal_grammar_matches_the_byte_scanner, Lynx.Except.ok_bind]
    change («decimal_source?/1» (decimalBinary [48, 49, 10]) >>= _) = _
    rw [decimal_grammar_matches_the_byte_scanner, Lynx.Except.ok_bind]
    change («decimal_source?/1» (decimalBinary [217, 161]) >>= _) = _
    rw [decimal_grammar_matches_the_byte_scanner, Lynx.Except.ok_bind]
    rfl
  · change («decimal_source?/1» (decimalBinary [43, 46, 53, 69, 45, 48, 49]) >>= _) = _
    rw [decimal_grammar_matches_the_byte_scanner, Lynx.Except.ok_bind]
    change («decimal_source?/1» (decimalBinary [49, 50, 46, 69, 43, 50]) >>= _) = _
    rw [decimal_grammar_matches_the_byte_scanner, Lynx.Except.ok_bind]
    change («decimal_source?/1» (decimalBinary [49, 69, 43]) >>= _) = _
    rw [decimal_grammar_matches_the_byte_scanner, Lynx.Except.ok_bind]
    change («decimal_source?/1» (decimalBinary [46, 101, 50]) >>= _) = _
    rw [decimal_grammar_matches_the_byte_scanner, Lynx.Except.ok_bind]
    change («decimal_source?/1» (decimalBinary [48, 49, 10]) >>= _) = _
    rw [decimal_grammar_matches_the_byte_scanner, Lynx.Except.ok_bind]
    change («decimal_source?/1» (decimalBinary [217, 161]) >>= _) = _
    rw [decimal_grammar_matches_the_byte_scanner, Lynx.Except.ok_bind]
    rfl

theorem decimal_component_examples (cache : Term) :
    «decimal_components_keep_the_sign_scale_and_cache:ensures/1» cache = .ok Term.true := by
  unfold «decimal_components_keep_the_sign_scale_and_cache:ensures/1»
  change (do
    let a ← «new/2» (decimalBinary [45, 48, 48, 49, 46, 50, 51, 48, 48, 69, 45, 48, 49]) cache
    let b ← «new/2» (decimalBinary [43, 48, 48, 49, 101, 48, 50]) cache
    let c ← «new/2» (decimalBinary [48, 46, 48, 48]) cache
    «=:=/2» (.tuple #[a, b, c]) _) = _
  have first : «parts/1» (decimalBinary [45, 48, 48, 49, 46, 50, 51, 48, 48, 69, 45, 48, 49]) =
      .ok (decimalComponents [48, 48, 49, 50, 51, 48, 48] (-5) true) := by
    apply parts_combine_coefficient_scale_and_sign _ [48, 48, 49, 46, 50, 51, 48, 48]
      [48, 48, 49] (some [50, 51, 48, 48]) (some [45, 48, 49]) (-1)
    · exact split_at_first_exponent_marker [48, 48, 49, 46, 50, 51, 48, 48] [45, 48, 49] 69 (by decide) (by decide) (by decide)
    · exact Erlang.binary.split_first 46 [48, 48, 49] [50, 51, 48, 48] (by decide)
    · exact short_exponent_clamps_the_decoded_value true [48, 49] 49 [] 1 rfl (by decide)
        (Elixir.BeamJQ.DecimalComparisonLawsTest.read_coefficient [49] (by simp) (by decide))
  have second : «parts/1» (decimalBinary [43, 48, 48, 49, 101, 48, 50]) =
      .ok (decimalComponents [48, 48, 49] 2 false) := by
    apply parts_combine_coefficient_scale_and_sign _ [48, 48, 49] [48, 48, 49] none (some [48, 50]) 2
    · exact split_at_first_exponent_marker [48, 48, 49] [48, 50] 101 (by decide) (by decide) (by decide)
    · exact Erlang.binary.split_absent 46 [48, 48, 49] (by decide)
    · have sign : «sign/1» (decimalBinary [48, 50]) = .ok (.tuple #[Term.false, decimalBinary [48, 50]]) := by
        cbv
      change «parse_exponent/1» (decimalBinary [48, 50]) = _
      unfold «parse_exponent/1»
      rw [sign, Lynx.Except.ok_bind]
      change («drop_leading_zeros/1» (decimalBinary [48, 50]) >>= _) = _
      rw [strip_leading_zeros_preserves_the_remaining_bytes, Lynx.Except.ok_bind]
      have decoded : «binary_to_integer/1» (decimalBinary [50]) = .ok (.integer 2) :=
        Elixir.BeamJQ.DecimalComparisonLawsTest.read_coefficient [50] (by simp) (by decide)
      have trimmed : ([48, 50] : List UInt8).dropWhile (· == 48) = [50] := rfl
      rw [trimmed]
      simp only [show decimalBinary [50] = .bitstring ⟨#[50]⟩ 0
        (Lynx.Term.Bitstring.valid_aligned _) from rfl] at decoded ⊢
      have size : «byte_size/1» (.bitstring ⟨#[50]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
          .ok (.integer 1) := rfl
      simp only [size, Lynx.Except.ok_bind, «>/2_integers», Lynx.Except.tryWith_ok,
        Lynx.Except.pure_eq_ok, Lynx.Except.guard_ok, decoded]
      rfl
  have third : «parts/1» (decimalBinary [48, 46, 48, 48]) =
      .ok (decimalComponents [48, 48, 48] (-2) false) := by
    apply parts_combine_coefficient_scale_and_sign _ [48, 46, 48, 48] [48] (some [48, 48]) none 0
    · exact split_preserves_an_exponentless_mantissa [48, 46, 48, 48] (by decide) (by decide)
    · exact Erlang.binary.split_first 46 [48] [48, 48] (by decide)
    · cbv
  simp only [«new/2», first, second, third, Lynx.Except.ok_bind, decimalComponents]
  exact «=:=/2_self» _

theorem special_decimal_examples (plus : Bool) :
    «special_decimal_words_preserve_the_sign_and_reject_nonzero_nan_payloads:ensures/1» (if plus then Term.true else Term.false) = .ok Term.true := by
  unfold «special_decimal_words_preserve_the_sign_and_reject_nonzero_nan_payloads:ensures/1»
  cases plus
  · change (do
      let a ← «parse/1» (decimalBinary [45, 105, 78, 102, 73, 110, 73, 116, 89])
      let b ← «parse/1» (decimalBinary [73, 78, 70])
      let c ← «parse/1» (decimalBinary [45, 115, 78, 97, 78, 48, 48, 48])
      let d ← «parse/1» (decimalBinary [115, 78, 97, 78, 48, 48, 49])
      let e ← «parse/1» (decimalBinary [105, 110, 102, 105, 110, 105, 116, 101])
      let f ← «parse/1» (decimalBinary [105, 110, 102, 10])
      «=:=/2» (.tuple #[a, b, c, d, e, f]) _) = _
    simp only [nondecimal_binaries_follow_the_special_grammar [45, 105, 78, 102, 73, 110, 73, 116, 89] (by decide),
      nondecimal_binaries_follow_the_special_grammar [73, 78, 70] (by decide),
      nondecimal_binaries_follow_the_special_grammar [45, 115, 78, 97, 78, 48, 48, 48] (by decide),
      nondecimal_binaries_follow_the_special_grammar [115, 78, 97, 78, 48, 48, 49] (by decide),
      nondecimal_binaries_follow_the_special_grammar [105, 110, 102, 105, 110, 105, 116, 101] (by decide),
      nondecimal_binaries_follow_the_special_grammar [105, 110, 102, 10] (by decide), Lynx.Except.ok_bind]
    rfl
  · change (do
      let a ← «parse/1» (decimalBinary [45, 105, 78, 102, 73, 110, 73, 116, 89])
      let b ← «parse/1» (decimalBinary [43, 73, 78, 70])
      let c ← «parse/1» (decimalBinary [45, 115, 78, 97, 78, 48, 48, 48])
      let d ← «parse/1» (decimalBinary [115, 78, 97, 78, 48, 48, 49])
      let e ← «parse/1» (decimalBinary [105, 110, 102, 105, 110, 105, 116, 101])
      let f ← «parse/1» (decimalBinary [105, 110, 102, 10])
      «=:=/2» (.tuple #[a, b, c, d, e, f]) _) = _
    simp only [nondecimal_binaries_follow_the_special_grammar [45, 105, 78, 102, 73, 110, 73, 116, 89] (by decide),
      nondecimal_binaries_follow_the_special_grammar [43, 73, 78, 70] (by decide),
      nondecimal_binaries_follow_the_special_grammar [45, 115, 78, 97, 78, 48, 48, 48] (by decide),
      nondecimal_binaries_follow_the_special_grammar [115, 78, 97, 78, 48, 48, 49] (by decide),
      nondecimal_binaries_follow_the_special_grammar [105, 110, 102, 105, 110, 105, 116, 101] (by decide),
      nondecimal_binaries_follow_the_special_grammar [105, 110, 102, 10] (by decide), Lynx.Except.ok_bind]
    rfl

set_option maxRecDepth 4096 in
theorem decimal_storage_examples (neg : Bool) : «decimal_storage_clamps_exponents_and_rounds_at_the_minimum:ensures/1» (if neg then Term.true else Term.false) =
    .ok Term.true := by
  unfold «decimal_storage_clamps_exponents_and_rounds_at_the_minimum:ensures/1»
  have zero := parsed_zero_clamps_scale_and_preserves_sign 1000000000 neg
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
  cases neg
  · change (do
      let a ← «parsed_decimal/1» (storageInput [48] 1000000000 false)
      let b ← «parsed_decimal/1» (storageInput [49] 1000000000 false)
      let c ← «parsed_decimal/1» (storageInput [52] (-1147483647) true)
      let d ← «parsed_decimal/1» (storageInput [53] (-1147483647) false)
      «=:=/2» (.tuple #[a, b, c, d]) _) = _
    simp only [zero, inf, below, halfway, Lynx.Except.ok_bind]
    exact «=:=/2_self» _
  · change (do
      let a ← «parsed_decimal/1» (storageInput [48] 1000000000 true)
      let b ← «parsed_decimal/1» (storageInput [49] 1000000000 false)
      let c ← «parsed_decimal/1» (storageInput [52] (-1147483647) true)
      let d ← «parsed_decimal/1» (storageInput [53] (-1147483647) false)
      «=:=/2» (.tuple #[a, b, c, d]) _) = _
    simp only [zero, inf, below, halfway, Lynx.Except.ok_bind]
    exact «=:=/2_self» _

theorem short_cache_from_source_law (cache : Term) :
    «short_decimal_arithmetic_reads_the_source_cache:ensures/1» cache = .ok Term.true := by
  open Elixir.BeamJQ.DecimalComparisonLawsTest in
  change («arithmetic_value/1» (cachedDecimal [53] (-1) false cache) >>= _) = _
  rw [short_decimal_uses_cache _ _ _ _ (by decide), Lynx.Except.ok_bind]
  exact «=:=/2_self» _

theorem decimal_source_builds_cache_law (neg : Bool) :
    «decimal_source_builds_cache:ensures/1» (if neg then Term.true else Term.false) = .ok Term.true := by
  cases neg
  · change (do
      let half ← «parse/1» (decimalBinary halfSpelling.bytes)
      let tiny ← «parse/1» (decimalBinary (tinySpelling false).bytes)
      let down ← «parse/1» (decimalBinary (minimumSpelling false).bytes)
      let up ← «parse/1» (decimalBinary (minimumSpelling true).bytes)
      «=:=/2» (.tuple #[half, tiny, down, up]) _) = _
    rw [half_source_creates_its_cache, Lynx.Except.ok_bind, tiny_source_creates_signed_zero_cache,
      Lynx.Except.ok_bind, minimum_source_rounds_then_creates_cache, Lynx.Except.ok_bind,
      minimum_source_rounds_then_creates_cache, Lynx.Except.ok_bind]
    exact «=:=/2_self» _
  · change (do
      let half ← «parse/1» (decimalBinary halfSpelling.bytes)
      let tiny ← «parse/1» (decimalBinary (tinySpelling true).bytes)
      let down ← «parse/1» (decimalBinary (minimumSpelling false).bytes)
      let up ← «parse/1» (decimalBinary (minimumSpelling true).bytes)
      «=:=/2» (.tuple #[half, tiny, down, up]) _) = _
    rw [half_source_creates_its_cache, Lynx.Except.ok_bind, tiny_source_creates_signed_zero_cache,
      Lynx.Except.ok_bind, minimum_source_rounds_then_creates_cache, Lynx.Except.ok_bind,
      minimum_source_rounds_then_creates_cache, Lynx.Except.ok_bind]
    exact «=:=/2_self» _

end Elixir.BeamJQ.DecimalInputLawsTest
