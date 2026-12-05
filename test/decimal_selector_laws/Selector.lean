module

public import Elixir.BeamJQ.DecimalSelectorLawsTest
public import Elixir.BeamJQ.Decimal
public import Elixir.BeamJQ.Evaluator.Navigation
public import Elixir.BeamJQ.Number
public import Elixir.BeamJQ.Path

@[expose] public section

namespace Elixir.BeamJQ.DecimalSelectorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Decimal
open Elixir.BeamJQ.Evaluator.Navigation
open Elixir.BeamJQ.Number
open Elixir.BeamJQ.Path
open Erlang.erlang

def decimal (digits exponent negative cached : Term) : Term :=
  .tuple #[.atom "decimal", digits, exponent, negative, cached]

def normalizedIndex (cached : Term.FiniteFloat) : Int :=
  min (max (cached.toRat.num.tdiv cached.toRat.den) (-2147483648)) 2147483647

theorem short_decimal_uses_cache (bytes : ByteArray) (valid : Term.Bitstring.Valid bytes 0)
    (exponent negative cached : Term) (short : bytes.size ≤ 17) :
    «arithmetic_value/1» (decimal (.bitstring bytes 0 valid) exponent negative cached) =
      .ok cached := by
  have shortInt : (bytes.size : Int) ≤ 17 := by exact_mod_cast short
  have withinLimit : compare (bytes.size : Int) 17 ≠ .gt :=
    fun larger => (Int.not_lt.mpr shortInt) (Int.compare_eq_gt.mp larger)
  simp [«arithmetic_value/1», «value/1», decimal, «is_binary/1», «byte_size/1», «>/2»,
    withinLimit, Term.true, Term.false]

theorem short_decimal_double (bytes : ByteArray) (valid : Term.Bitstring.Valid bytes 0)
    (exponent negative cached : Term) (short : bytes.size ≤ 17) :
    «double/1» (decimal (.bitstring bytes 0 valid) exponent negative cached) = «double/1» cached := by
  conv => lhs; unfold «double/1» decimal
  change («arithmetic_value/1» (decimal (.bitstring bytes 0 valid) exponent negative cached) >>= _) = _
  rw [short_decimal_uses_cache _ _ _ _ _ short, Lynx.Except.ok_bind]

private theorem max_integer (left right : Int) :
    «max/2» (.integer left) (.integer right) = .ok (.integer (max left right)) := by
  by_cases order : right ≤ left
  · simp [«max/2», Int.isGE_compare, order, Int.max_eq_left order]
  · simp [«max/2», Int.isGE_compare, order, Int.max_eq_right (Int.le_of_not_le order)]

private theorem min_integer (left right : Int) :
    «min/2» (.integer left) (.integer right) = .ok (.integer (min left right)) := by
  simp [«min/2», Int.isLE_compare, Int.min_def]
  split <;> rfl

theorem short_float_index (bytes : ByteArray) (valid : Term.Bitstring.Valid bytes 0)
    (exponent negative : Term) (cached : Term.FiniteFloat) (short : bytes.size ≤ 17) :
    «index/1» (decimal (.bitstring bytes 0 valid) exponent negative (.float cached)) =
      .ok (.integer (normalizedIndex cached)) := by
  unfold «index/1»
  change («double/1» (decimal (.bitstring bytes 0 valid) exponent negative (.float cached)) >>= _) = _
  rw [short_decimal_double _ _ _ _ _ short]
  have asFloat : «double/1» (.float cached) = .ok (.float cached) := by
    unfold «double/1»
    rfl
  rw [asFloat, Lynx.Except.ok_bind]
  simp [«trunc/1», max_integer, min_integer, normalizedIndex]

private theorem binary_shape (term : Term) (binary : «is_binary/1» term = .ok Term.true) :
    ∃ (bytes : ByteArray) (valid : Term.Bitstring.Valid bytes 0), term = .bitstring bytes 0 valid := by
  cases term <;> try (simp [«is_binary/1», Term.true, Term.false] at binary; done)
  case bitstring bytes bits valid =>
    obtain ⟨bits, inRange⟩ := bits
    cases bits with
    | zero => exact ⟨bytes, valid, rfl⟩
    | succ bits => simp [«is_binary/1», Term.true, Term.false] at binary

theorem index_uses_cached_float_law (digits exponent negative cached : Term)
    (h : «index_uses_cached_float:requires/4» digits exponent negative cached = .ok Term.true) :
    «index_uses_cached_float:ensures/4» digits exponent negative cached = .ok Term.true := by
  unfold «index_uses_cached_float:requires/4» at h
  simp only [Term.true, Lynx.Except.andAlso_eq_true] at h
  obtain ⟨⟨binary, byteLimit⟩, isFloat⟩ := h
  obtain ⟨bytes, valid, rfl⟩ := binary_shape digits binary
  have shortInt : (bytes.size : Int) ≤ 17 := by
    simpa [«byte_size/1», «=</2», Int.isLE_compare, Term.true, Term.false] using byteLimit
  have short : bytes.size ≤ 17 := by exact_mod_cast shortInt
  cases cached <;> try (simp [«is_float/1», Term.true, Term.false] at isFloat; done)
  rename_i float
  unfold «index_uses_cached_float:ensures/4»
  change («index/1» (decimal (.bitstring bytes 0 valid) exponent negative (.float float)) >>= _) = _
  rw [short_float_index _ _ _ _ _ short, Lynx.Except.ok_bind]
  simp [«trunc/1», max_integer, min_integer, normalizedIndex, «=:=/2»]

theorem ordered_decimal (digits exponent negative cached rest ordered : Term) (index : Int)
    (normalized : «index/1» (decimal digits exponent negative cached) = .ok (.integer index)) :
    «ordered_location/2» (.cons (decimal digits exponent negative cached) rest) ordered =
      «ordered_location/2» rest (.cons (.integer index) ordered) := by
  conv => lhs; unfold «ordered_location/2»
  unfold decimal at normalized
  simp [decimal, «is_number/1», «is_tuple/1», «tuple_size/1», «element/2», «==/2»,
    Term.true, Term.false, normalized]

theorem alias_normalizes_identically (digits₁ digits₂ : ByteArray)
    (valid₁ : Term.Bitstring.Valid digits₁ 0) (valid₂ : Term.Bitstring.Valid digits₂ 0)
    (exponent₁ exponent₂ sign₁ sign₂ rest ordered : Term) (cached₁ cached₂ : Term.FiniteFloat)
    (short₁ : digits₁.size ≤ 17) (short₂ : digits₂.size ≤ 17)
    (same : normalizedIndex cached₁ = normalizedIndex cached₂) :
    «ordered_location/2» (.cons (decimal (.bitstring digits₁ 0 valid₁) exponent₁ sign₁ (.float cached₁)) rest)
        ordered =
      «ordered_location/2» (.cons (decimal (.bitstring digits₂ 0 valid₂) exponent₂ sign₂ (.float cached₂)) rest)
        ordered := by
  rw [ordered_decimal _ _ _ _ _ _ _ (short_float_index _ _ _ _ _ short₁),
    ordered_decimal _ _ _ _ _ _ _ (short_float_index _ _ _ _ _ short₂), same]

private def threeTenths : Term.FiniteFloat := ⟨false, 1021, 900719925474099⟩
private def eightTenths : Term.FiniteFloat := ⟨false, 1022, 2702159776422298⟩
private def rowKey : Term := .bitstring ⟨#[114, 111, 119]⟩ 0 (by decide)

private theorem normalize_literal (bytes : ByteArray) (valid : Term.Bitstring.Valid bytes 0)
    (short : bytes.size ≤ 17) (cached : Term.FiniteFloat) (zero : normalizedIndex cached = 0) :
    «ordered_location/2»
      (.cons (decimal (.bitstring bytes 0 valid) (.integer (-1)) Term.false (.float cached))
        (.cons rowKey .nil)) .nil =
      .ok (.cons rowKey (.cons (.integer 0) .nil)) := by
  rw [ordered_decimal _ _ _ _ _ _ _ (short_float_index _ _ _ _ _ short), zero]
  rw [«ordered_location/2»]
  change «ordered_location/2» .nil _ = _
  rw [«ordered_location/2»]
  rfl

private theorem row_slots_same :
    «separate_locations?/2» (.cons rowKey (.cons (.integer 0) .nil))
      (.cons rowKey (.cons (.integer 0) .nil)) = .ok Term.false := by
  rw [«separate_locations?/2»]
  simp [«=:=/2», Term.true]
  rw [«separate_locations?/2»]
  simp [«=:=/2», Term.true]
  rw [«separate_locations?/2»]
  rfl

theorem fractional_aliases_preserve_provenance_law (id items : Term) :
    «fractional_aliases_preserve_provenance:ensures/2» id items = .ok Term.true := by
  have first := normalize_literal ⟨#[51]⟩ (by decide) (by decide) threeTenths (by decide +kernel)
  have second := normalize_literal ⟨#[56]⟩ (by decide) (by decide) eightTenths (by decide +kernel)
  simp [«fractional_aliases_preserve_provenance:ensures/2», «binding_changes_path?/3»,
    «=:=/2», «=/=/2», «and/2», Term.true, Term.false, Term.list,
    threeTenths, eightTenths, rowKey, decimal] at first second ⊢
  rw [first, Lynx.Except.ok_bind, second, Lynx.Except.ok_bind]
  have same := row_slots_same
  unfold rowKey at same
  rw [same]
  rfl

end Elixir.BeamJQ.DecimalSelectorLawsTest
