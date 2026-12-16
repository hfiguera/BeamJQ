module

public import DecimalEndpoints
public import Lexical
public import SourceExamples
public import SourceDouble

@[expose] public section

namespace Elixir.BeamJQ.Verification.N05LawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Decimal Elixir.BeamJQ.DecimalInputLawsTest
open Elixir.BeamJQ.Path Elixir.BeamJQ.Number
open Elixir.BeamJQ.ValueLawsTest Erlang.erlang

private theorem parsed_bound_matches_binary64 (source : DecimalSpelling) (size fallback : Term)
    (rounded : Binary64Bound) (decoded : «double/1» source.result = .ok rounded.encode) :
    «slice_bound/3» source.result size fallback =
      «slice_bound/3» (wrapped rounded.encode) size fallback := by
  obtain ⟨digits, exponent, sign, cache, shape⟩ := source.result_has_decimal_shape
  rw [shape] at decoded ⊢
  exact decimal_bound_matches_binary64 digits exponent sign cache size fallback rounded decoded

theorem parsed_endpoints_use_modeled_range (size : Term) (first last : DecimalSpelling)
    (lower upper : Binary64Bound)
    (start : first.binary64 = .ok lower.encode)
    (stop : last.binary64 = .ok upper.encode) :
    «parse/1» (decimalBinary first.bytes) = .ok (parsedValue first.result) ∧
      «parse/1» (decimalBinary last.bytes) = .ok (parsedValue last.result) ∧
      «slice_range/2» size (sliceKey first.result last.result) =
        «slice_range/2» size (sliceKey (wrapped lower.encode) (wrapped upper.encode)) :=
  ⟨parse_fills_modeled_cache first, parse_fills_modeled_cache last,
    range_uses_equivalent_bounds _ _ _ _ _
      (parsed_bound_matches_binary64 first size (.integer 0) lower (first.double_eq_model.trans start))
      (parsed_bound_matches_binary64 last size size upper (last.double_eq_model.trans stop))⟩

theorem parsed_endpoints_select_utf8_scalars {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) (first last : DecimalSpelling)
    (left right shiftedFirst shiftedLast : Term.FiniteFloat)
    (start : first.binary64 = .ok (.float left))
    (stop : last.binary64 = .ok (.float right))
    (firstPosition : relativeFloat values.length left = some shiftedFirst)
    (lastPosition : relativeFloat values.length right = some shiftedLast) :
    let lower := (startSlot values.length shiftedFirst).toNat
    let upper := (stopSlot values.length shiftedFirst shiftedLast).toNat
    «parse/1» (decimalBinary first.bytes) = .ok (parsedValue first.result) ∧
      «parse/1» (decimalBinary last.bytes) = .ok (parsedValue last.result) ∧
      ∃ selected, Utf8Chunks ((values.drop lower).take (upper - lower)) selected ∧
        «access/2» (ofBits bits) (sliceKey first.result last.result) =
          .ok (boundResult (ofBits selected)) := by
  have size : (0 : Int) ≤ values.length := by omega
  obtain ⟨parsedFirst, parsedLast, same⟩ := parsed_endpoints_use_modeled_range
    (.integer values.length) first last (.finite left) (.finite right) start stop
  have normalized := same.trans (finite_range values.length left right shiftedFirst shiftedLast
    size firstPosition lastPosition)
  obtain ⟨lower, ordered, within⟩ := normalized_slots_in_bounds values.length shiftedFirst shiftedLast size
  refine ⟨parsedFirst, parsedLast, ?_⟩
  apply string_access_uses_normalized_span encoding
  · omega
  · omega
  · simpa [Int.toNat_of_nonneg lower, Int.toNat_of_nonneg (Int.le_trans lower ordered)] using normalized

theorem accepted_endpoints_use_modeled_range (size firstSource lastSource : Term)
    (firstBinary : «is_binary/1» firstSource = .ok Term.true)
    (lastBinary : «is_binary/1» lastSource = .ok Term.true)
    (firstAccepted : «decimal_source?/1» firstSource = .ok Term.true)
    (lastAccepted : «decimal_source?/1» lastSource = .ok Term.true) :
    ∃ first last : DecimalSpelling,
      firstSource = decimalBinary first.bytes ∧ lastSource = decimalBinary last.bytes ∧
      «parse/1» firstSource = .ok (parsedValue first.result) ∧
      «parse/1» lastSource = .ok (parsedValue last.result) ∧
      ∀ lower upper : Binary64Bound, first.binary64 = .ok lower.encode →
        last.binary64 = .ok upper.encode →
        «slice_range/2» size (sliceKey first.result last.result) =
          «slice_range/2» size (sliceKey (wrapped lower.encode) (wrapped upper.encode)) := by
  obtain ⟨first, firstBytes, firstParsed⟩ :=
    scanner_accepted_binary_builds_cache firstSource firstBinary firstAccepted
  obtain ⟨last, lastBytes, lastParsed⟩ :=
    scanner_accepted_binary_builds_cache lastSource lastBinary lastAccepted
  refine ⟨first, last, firstBytes, lastBytes, firstParsed, lastParsed, ?_⟩
  intro lower upper start stop
  exact (parsed_endpoints_use_modeled_range size first last lower upper start stop).2.2

theorem accepted_endpoints_select_utf8_scalars {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) (firstSource lastSource : Term)
    (firstBinary : «is_binary/1» firstSource = .ok Term.true)
    (lastBinary : «is_binary/1» lastSource = .ok Term.true)
    (firstAccepted : «decimal_source?/1» firstSource = .ok Term.true)
    (lastAccepted : «decimal_source?/1» lastSource = .ok Term.true) :
    ∃ first last : DecimalSpelling,
      firstSource = decimalBinary first.bytes ∧ lastSource = decimalBinary last.bytes ∧
      «parse/1» firstSource = .ok (parsedValue first.result) ∧
      «parse/1» lastSource = .ok (parsedValue last.result) ∧
      ∀ left right shiftedFirst shiftedLast : Term.FiniteFloat,
        first.binary64 = .ok (.float left) → last.binary64 = .ok (.float right) →
        relativeFloat values.length left = some shiftedFirst →
        relativeFloat values.length right = some shiftedLast →
        let lower := (startSlot values.length shiftedFirst).toNat
        let upper := (stopSlot values.length shiftedFirst shiftedLast).toNat
        ∃ selected, Utf8Chunks ((values.drop lower).take (upper - lower)) selected ∧
          «access/2» (ofBits bits) (sliceKey first.result last.result) =
            .ok (boundResult (ofBits selected)) := by
  obtain ⟨first, last, firstBytes, lastBytes, firstParsed, lastParsed, _⟩ :=
    accepted_endpoints_use_modeled_range (.integer values.length) firstSource lastSource
      firstBinary lastBinary firstAccepted lastAccepted
  refine ⟨first, last, firstBytes, lastBytes, firstParsed, lastParsed, ?_⟩
  intro left right shiftedFirst shiftedLast start stop firstPosition lastPosition
  exact (parsed_endpoints_select_utf8_scalars encoding first last left right shiftedFirst shiftedLast
    start stop firstPosition lastPosition).2.2

set_option maxRecDepth 4096 in
theorem half_source_selects_the_first_scalar (ascii : Bool) :
    «parsed_half_slices_the_first_utf8_scalar:ensures/1» (if ascii then Term.true else Term.false) = .ok Term.true := by
  unfold «parsed_half_slices_the_first_utf8_scalar:ensures/1»
  change («parse/1» (decimalBinary halfSpelling.bytes) >>= _) = _
  rw [half_source_creates_its_cache, Lynx.Except.ok_bind]
  cases ascii <;> cbv

end Elixir.BeamJQ.Verification.N05LawsTest
