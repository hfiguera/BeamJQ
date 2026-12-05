module

public import StringAccess
public import DecimalDouble

@[expose] public section

namespace Elixir.BeamJQ.Verification.N05LawsTest

open Lynx (Term)
open Elixir.BeamJQ.Path Elixir.BeamJQ.Number Erlang.erlang
open Elixir.BeamJQ.ArrayDeletion
open Elixir.BeamJQ.DecimalComparisonLawsTest
open Elixir.BeamJQ.ValueLawsTest
open Lynx.Term.Bitstring

def decimalTerm (digits exponent sign cache : Term) : Term :=
  .tuple #[.atom "decimal", digits, exponent, sign, cache]

inductive Binary64Bound where
  | finite (value : Term.FiniteFloat)
  | negativeInfinity
  | positiveInfinity

def Binary64Bound.encode : Binary64Bound → Term
  | .finite value => .float value
  | .negativeInfinity => .atom "negative_infinity"
  | .positiveInfinity => .atom "positive_infinity"

theorem decimal_bound_matches_binary64 (digits exponent sign cache size default : Term)
    (rounded : Binary64Bound)
    (conversion : «double/1» (decimalTerm digits exponent sign cache) = .ok rounded.encode) :
    «slice_bound/3» (decimalTerm digits exponent sign cache) size default =
      «slice_bound/3» (wrapped rounded.encode) size default := by
  unfold «slice_bound/3» at *
  have stored : «double/1» (.tuple #[.atom "decimal", digits, exponent, sign, cache]) = .ok rounded.encode :=
    conversion
  have wrappedDouble : «double/1» (.tuple #[.atom "number", rounded.encode]) = .ok rounded.encode := by
    cases rounded <;> rw [«double/1».eq_def] <;> rfl
  simp [decimalTerm, wrapped, «is_number/1», «is_tuple/1», «element/2», «tuple_size/1»,
    «==/2», Lynx.Except.orElse, Lynx.Except.andAlso, Term.true, Term.false, stored, wrappedDouble]

private theorem fields_find_endpoints (first last : Term) :
    ∃ fields, Elixir.BeamJQ.Object.«fields/1» (sliceKey first last) = .ok fields ∧
      Term.getMapKeys
        [.bitstring ⟨#[101, 110, 100]⟩ 0 (by decide),
          .bitstring ⟨#[115, 116, 97, 114, 116]⟩ 0 (by decide)] fields = [last, first] :=
  ⟨_, rfl, rfl⟩

theorem range_uses_equivalent_bounds (size first last left right : Term)
    (start : «slice_bound/3» first size (.integer 0) = «slice_bound/3» left size (.integer 0))
    (stop : «slice_bound/3» last size size = «slice_bound/3» right size size) :
    «slice_range/2» size (sliceKey first last) = «slice_range/2» size (sliceKey left right) := by
  obtain ⟨original, readRaw, raw⟩ := fields_find_endpoints first last
  obtain ⟨converted, readConverted, rounded⟩ := fields_find_endpoints left right
  unfold «slice_range/2»
  simp only [readRaw, readConverted, Lynx.Except.ok_bind, raw, rounded, start, stop]

theorem long_decimal_span_uses_modeled_binary64 (size : Term)
    (first last : LongDecimal) (lower upper : Binary64Bound)
    (start : first.binary64 = .ok lower.encode) (stop : last.binary64 = .ok upper.encode) :
    «slice_range/2» size (sliceKey first.encode last.encode) =
      «slice_range/2» size (sliceKey (wrapped lower.encode) (wrapped upper.encode)) := by
  have decodeFirst := first.double_eq_model.trans start
  have decodeLast := last.double_eq_model.trans stop
  exact range_uses_equivalent_bounds _ _ _ _ _
    (decimal_bound_matches_binary64 _ _ _ _ _ _ lower decodeFirst)
    (decimal_bound_matches_binary64 _ _ _ _ _ _ upper decodeLast)

theorem long_decimal_string_has_scalar_span {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) (first last : LongDecimal)
    (left right shiftedFirst shiftedLast : Term.FiniteFloat)
    (start : first.binary64 = .ok (.float left)) (stop : last.binary64 = .ok (.float right))
    (firstPosition : relativeFloat values.length left = some shiftedFirst)
    (lastPosition : relativeFloat values.length right = some shiftedLast) :
    let lower := (startSlot values.length shiftedFirst).toNat
    let upper := (stopSlot values.length shiftedFirst shiftedLast).toNat
    ∃ selected, Utf8Chunks ((values.drop lower).take (upper - lower)) selected ∧
      «access/2» (ofBits bits) (sliceKey first.encode last.encode) = .ok (boundResult (ofBits selected)) := by
  have size : (0 : Int) ≤ values.length := by omega
  have same := long_decimal_span_uses_modeled_binary64 (.integer values.length) first last
    (.finite left) (.finite right) start stop
  have normalized := same.trans (finite_range values.length left right shiftedFirst shiftedLast
    size firstPosition lastPosition)
  obtain ⟨lower, ordered, within⟩ := normalized_slots_in_bounds values.length shiftedFirst shiftedLast size
  apply string_access_uses_normalized_span encoding
  · omega
  · omega
  · simpa [Int.toNat_of_nonneg lower, Int.toNat_of_nonneg (Int.le_trans lower ordered)] using normalized

theorem cached_decimal_span_law (size : Term)
    (required : «decimal_endpoints_use_their_cached_binary64_value:requires/1» size = .ok Term.true) :
    «decimal_endpoints_use_their_cached_binary64_value:ensures/1» size = .ok Term.true := by
  unfold «decimal_endpoints_use_their_cached_binary64_value:requires/1» at required
  obtain ⟨integer, valid⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp required
  obtain ⟨size, rfl, nonnegative⟩ := nonnegative_integer size integer valid
  let zero : Term.FiniteFloat := ⟨true, 0, 0⟩
  let left := cachedDecimal [49] (-1000) true (.float zero)
  let right := decimalTerm (.atom "infinity") (.integer 0) Term.false (.atom "positive_infinity")
  have leftConverted : «double/1» left = .ok (Binary64Bound.finite zero).encode := by
    conv => lhs; rw [«double/1».eq_def]
    change («double/1» (.float zero)) = _
    rw [«double/1».eq_def]
    rfl
  have rightConverted : «double/1» right = .ok Binary64Bound.positiveInfinity.encode := by
    conv => lhs; rw [«double/1».eq_def]
    change («double/1» (.atom "positive_infinity")) = _
    rw [«double/1».eq_def]
    rfl
  have compare := range_uses_equivalent_bounds (.integer size) left right _ _
      (decimal_bound_matches_binary64 _ _ _ _ _ _ (.finite zero) leftConverted)
      (decimal_bound_matches_binary64 _ _ _ _ _ _ .positiveInfinity rightConverted)
  simp only [Binary64Bound.encode] at compare
  have lower :
      «slice_bound/3» (wrapped (.float zero)) (.integer size) (.integer 0) =
        .ok (boundResult (.float zero)) := by
    have sign : zero.toRat = 0 := by decide +kernel
    have position : «clip_bound/2» (.float zero) (.integer size) = .ok (.float zero) := by
      have sizeRat : (0 : Rat) ≤ (size : Rat) := by exact_mod_cast nonnegative
      unfold «clip_bound/2» «position/2»
      simp [«</2», «min/2», «max/2», Term.compare_step, Term.Compare.compareStep,
        Term.Compare.ratCompare, compareOfLessAndEq, sign, Term.false]
      by_cases positive : (0 : Rat) < (size : Rat)
      · simp [positive]
      · simpa [positive] using Rat.le_antisymm sizeRat (Rat.not_lt.mp positive)
    simp [wrapped, boundResult, «slice_bound/3», «double/1».eq_def, «is_number/1», «is_tuple/1»,
      «element/2», «tuple_size/1», «==/2», Lynx.Except.orElse, Lynx.Except.andAlso,
      Term.true, Term.false, position]
  have upper : «slice_bound/3» (wrapped (.atom "positive_infinity")) (.integer size) (.integer size) =
      .ok (boundResult (.integer size)) := (special_bound _ _).2.2
  have slots : «slice_span/2» (.float zero) (.integer size) = .ok (.tuple #[.integer 0, .integer size]) := by
    have floors : zero.toRat.floor = 0 := by decide +kernel
    simp [«slice_span/2», «floor/1», «ceil/1», floors, max_int, Int.max_eq_right nonnegative]
  have range := resolves_range _ _ _ _ _ _ _ lower upper slots
  change (do
    let key ← «slice_key/2» left right
    let observed ← «slice_range/2» (.integer size) key
    «=:=/2» observed (rangeResult 0 size)) = _
  rw [slice_key_resolves, Lynx.Except.ok_bind, compare, range, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

private def overflowEndpoint (negative : Bool) (cache : Term) : LongDecimal :=
  ⟨[49, 50, 51, 52, 53, 54, 55, 56, 57, 49, 50, 51, 52, 53, 54, 55, 56], 57, [],
    1000, negative, cache, rfl, by decide⟩

private theorem overflow_endpoint_binary64 (negative : Bool) (cache : Term) :
    (overflowEndpoint negative cache).binary64 =
      .ok ((if negative then Binary64Bound.negativeInfinity else .positiveInfinity).encode) := by
  unfold LongDecimal.binary64
  have large : 309 < shiftedExponent (overflowEndpoint negative cache).exponent
      (overflowEndpoint negative cache).remaining := by
    change (309 : Int) < 1001
    decide
  rw [stored_number_overflows_at_large_exponents _ _ _ large]
  cases negative <;> rfl

theorem long_decimal_overflow_span_law (size cache : Term)
    (required : «long_decimal_overflow_clips_to_both_container_edges:requires/2» size cache = .ok Term.true) :
    «long_decimal_overflow_clips_to_both_container_edges:ensures/2» size cache = .ok Term.true := by
  unfold «long_decimal_overflow_clips_to_both_container_edges:requires/2» at required
  obtain ⟨integer, valid⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp required
  obtain ⟨size, rfl, nonnegative⟩ := nonnegative_integer size integer valid
  have same := long_decimal_span_uses_modeled_binary64 (.integer size) (overflowEndpoint true cache)
    (overflowEndpoint false cache) .negativeInfinity .positiveInfinity
    (overflow_endpoint_binary64 true cache) (overflow_endpoint_binary64 false cache)
  simp only [Binary64Bound.encode] at same
  have span : «slice_span/2» (.integer 0) (.integer size) = .ok (.tuple #[.integer 0, .integer size]) := by
    simp [«slice_span/2», «floor/1», «ceil/1», max_int, Int.max_eq_right nonnegative]
  have clipped := resolves_range _ _ _ _ _ _ _
    (special_bound (.integer size) (.integer 0)).2.1 (special_bound (.integer size) (.integer size)).2.2 span
  change (do
    let key ← «slice_key/2» (overflowEndpoint true cache).encode (overflowEndpoint false cache).encode
    let results ← «slice_range/2» (.integer size) key
    «=:=/2» results (rangeResult 0 size)) = _
  rw [slice_key_resolves, Lynx.Except.ok_bind, same, clipped, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

end Elixir.BeamJQ.Verification.N05LawsTest
