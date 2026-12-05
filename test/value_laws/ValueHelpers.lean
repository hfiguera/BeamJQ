module

public import Value
public import Elixir.BeamJQ.Number
public import Elixir.BeamJQ.Object

@[expose] public section

namespace Elixir.BeamJQ.ValueLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Value
open Elixir.BeamJQ.Number
open Erlang.erlang

theorem invalid_boolean_conversion_law (value : Term)
    (required : «boolean_conversion_reports_the_invalid_value:requires/1» value = .ok Term.true) :
    «boolean_conversion_reports_the_invalid_value:ensures/1» value = .ok Term.true := by
  simp only [«boolean_conversion_reports_the_invalid_value:requires/1», Term.true,
    Lynx.Except.andAlso_eq_true] at required
  unfold «boolean_conversion_reports_the_invalid_value:ensures/1» «toboolean/1»
  split
  · have different := required.1.1
    change Except.ok Term.false = Except.ok Term.true at different
    simp [Term.false, Term.true] at different
  · have different := required.1.2
    change Except.ok Term.false = Except.ok Term.true at different
    simp [Term.false, Term.true] at different
  · have diagnostic := required.2
    obtain ⟨message, built, _⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp diagnostic
    simp [built, «=:=/2»]

private theorem binary_shape (term : Term) (binary : «is_binary/1» term = .ok Term.true) :
    ∃ (bytes : ByteArray) (valid : Term.Bitstring.Valid bytes 0), term = .bitstring bytes 0 valid := by
  cases term <;> try (simp [«is_binary/1», Term.true, Term.false] at binary; done)
  case bitstring bytes bits valid =>
    obtain ⟨bits, inRange⟩ := bits
    cases bits with
    | zero => exact ⟨bytes, valid, rfl⟩
    | succ bits => simp [«is_binary/1», Term.true, Term.false] at binary

theorem join_converts_string_law (text : Term)
    (required : «join_text_leaves_strings_as_they_are:requires/1» text = .ok Term.true) :
    «join_text_leaves_strings_as_they_are:ensures/1» text = .ok Term.true := by
  obtain ⟨bytes, valid, rfl⟩ := binary_shape text required
  unfold «join_text_leaves_strings_as_they_are:ensures/1»
  change «=:=/2» (.bitstring bytes 0 valid) (.bitstring bytes 0 valid) = _
  simp [«=:=/2»]

theorem utf8_byte_count (bytes : ByteArray) (valid : Term.Bitstring.Valid bytes 0) :
    «utf8bytelength/1» (.bitstring bytes 0 valid) =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "number", .integer bytes.size]]) := rfl

theorem binary_byte_count_law (text : Term)
    (h : «binary_length_counts_bytes:requires/1» text = .ok Term.true) :
    «binary_length_counts_bytes:ensures/1» text = .ok Term.true := by
  obtain ⟨bytes, valid, rfl⟩ := binary_shape text h
  simp [«binary_length_counts_bytes:ensures/1», utf8_byte_count, «byte_size/1», «=:=/2»]

theorem ordered_object_has_law (fields key order : Term)
    (h : «object_presence_checks_own_fields:requires/3» fields key order = .ok Term.true) :
    «object_presence_checks_own_fields:ensures/3» fields key order = .ok Term.true := by
  unfold «object_presence_checks_own_fields:requires/3» at h
  cases fields <;> simp [«is_map/1», Term.true, Term.false] at h
  obtain ⟨bytes, valid, rfl⟩ := binary_shape key h
  simp [«object_presence_checks_own_fields:ensures/3», «has/2», «is_map/1», «is_binary/1»,
    Elixir.BeamJQ.Object.«fields/1», «=:=/2», Term.getMapKeys, «is_map_key/2», Term.true]

theorem plain_object_has_law (fields key : Term)
    (h : «plain_object_presence_checks_own_fields:requires/2» fields key = .ok Term.true) :
    «plain_object_presence_checks_own_fields:ensures/2» fields key = .ok Term.true := by
  unfold «plain_object_presence_checks_own_fields:requires/2» at h
  cases fields <;> simp [«is_map/1», Term.true, Term.false] at h
  rename_i entries
  obtain ⟨tagAbsent, binary⟩ := h
  obtain ⟨bytes, valid, rfl⟩ := binary_shape key binary
  let structKey := Term.atom "__struct__"
  let matchesStruct := fun (entry : Term × Term) => Term.equalExact (structKey.fuel entry.1) structKey entry.1
  have absent : entries.any matchesStruct = false := by
    cases found : entries.any matchesStruct
    · rfl
    · have checked : «is_map_key/2» structKey (.map entries) = .ok Term.true := by
        change Except.ok (if entries.any matchesStruct then Term.true else Term.false) = _
        rw [found]
        rfl
      change («is_map_key/2» structKey (.map entries) >>= «not/1») = .ok Term.true at tagAbsent
      rw [checked, Lynx.Except.ok_bind] at tagAbsent
      simp [«not/1», Term.false, Term.true] at tagAbsent
  have missing : entries.find? matchesStruct = none :=
    List.find?_eq_none.mpr (List.any_eq_false.mp absent)
  have located : (entries.find? fun entry => Term.equalExact (structKey.fuel entry.1) structKey entry.1) = none := missing
  have unpacked : Term.getMapKeys [.atom "__struct__", .atom "fields"] (.map entries) = [] := by
    change Term.getMapKeys [structKey, .atom "fields"] (.map entries) = []
    simp only [Term.getMapKeys, List.mapM, List.mapM.loop, Bind.bind, located]
    rfl
  simp [«plain_object_presence_checks_own_fields:ensures/2», «has/2», «is_map/1», «is_binary/1»,
    Elixir.BeamJQ.Object.«fields/1», unpacked, «=:=/2», «is_map_key/2», Term.true]

theorem numeric_magnitude_law (value : Term)
    (h : «magnitude_of_finite_numbers:requires/1» value = .ok Term.true) :
    «magnitude_of_finite_numbers:ensures/1» value = .ok Term.true := by
  unfold «magnitude_of_finite_numbers:requires/1» at h
  cases value <;> simp [«is_number/1», Term.true, Term.false] at h
  all_goals simp [«magnitude_of_finite_numbers:ensures/1», «absolute/1», «is_number/1», «abs/1», «=:=/2», Term.true]

theorem decimal_magnitude_law (digits exponent value : Term)
    (h : «magnitude_clears_decimal_sign:requires/3» digits exponent value = .ok Term.true) :
    «magnitude_clears_decimal_sign:ensures/3» digits exponent value = .ok Term.true := by
  unfold «magnitude_clears_decimal_sign:requires/3» at h
  cases value <;> simp [«is_number/1», Term.true, Term.false] at h
  all_goals
    obtain ⟨bytes, valid, rfl⟩ := binary_shape digits (by simpa [Term.true] using h)
    simp [«magnitude_clears_decimal_sign:ensures/3», «absolute/1»,
      Elixir.BeamJQ.Decimal.«negate/1», «element/2», «=:=/2», Term.true, Term.false]
    split
    all_goals
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, true_and, and_true] at *
      first
      | (rename_i matched
         rcases matched with ⟨_, _, _, _⟩
         subst_vars
         rfl)
      | (rename_i never
         exact (never _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩).elim)

end Elixir.BeamJQ.ValueLawsTest
