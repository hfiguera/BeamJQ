module

public import DecimalEndpoints
public import SourceExamples
public import SourceDouble

@[expose] public section

namespace Elixir.BeamJQ.Verification.N05LawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Decimal Elixir.BeamJQ.DecimalInputLawsTest
open Elixir.BeamJQ.Path Elixir.BeamJQ.Number
open Elixir.BeamJQ.ValueLawsTest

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

set_option maxRecDepth 4096 in
theorem half_source_selects_the_first_scalar :
    «parsed_half_slices_the_first_utf8_scalar:ensures/0» = .ok Term.true := by
  unfold «parsed_half_slices_the_first_utf8_scalar:ensures/0»
  change («parse/1» (decimalBinary halfSpelling.bytes) >>= _) = _
  rw [half_source_creates_its_cache, Lynx.Except.ok_bind]
  cbv

end Elixir.BeamJQ.Verification.N05LawsTest
