module

public import ArrayPresence
public import Explode
public import Length
public import Lynx.Modules.Erlang.lists

@[expose] public section

namespace Elixir.BeamJQ.ValueLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Value
open Elixir.BeamJQ.Number («double/1»)
open Erlang.erlang

abbrev validCodepointRange (value : Term.FiniteFloat) : Prop :=
  -1 < value.toRat ∧ value.toRat < 0x110000

def normalizedCodepoint (value : Term.FiniteFloat) : Int :=
  if validCodepointRange value then
    let integer := truncatedFloat value
    if 0xd800 ≤ integer ∧ integer ≤ 0xdfff then 0xfffd else integer
  else 0xfffd

private theorem lower_codepoint_bound (value : Term.FiniteFloat) :
    «>/2» (.float value) (.integer (-1)) = .ok (flag (decide (-1 < value.toRat))) := by
  rw [«>/2», Term.compare_step]
  simp [Term.Compare.compareStep, (rat_order_flags value.toRat (-1)).2, flag]

private theorem upper_codepoint_bound (value : Term.FiniteFloat) :
    «</2» (.float value) (.integer 0x110000) = .ok (flag (decide (value.toRat < 0x110000))) := by
  rw [«</2», Term.compare_step]
  simp [Term.Compare.compareStep, (rat_order_flags value.toRat 0x110000).1, flag]

theorem finite_codepoint_normalizes (value : Term.FiniteFloat) :
    «normalize_codepoint/1» (.float value) = .ok (.integer (normalizedCodepoint value)) := by
  unfold «normalize_codepoint/1»
  by_cases lower : -1 < value.toRat <;> by_cases upper : value.toRat < 0x110000
  all_goals
    simp [lower_codepoint_bound, upper_codepoint_bound, normalizedCodepoint, flag, lower, upper,
      «is_number/1», «is_integer/1», «trunc/1», truncatedFloat, «>=/2_integers», «=</2»,
      Int.isLE_compare, Term.true, Term.false]
  by_cases start : 0xd800 ≤ truncatedFloat value <;> by_cases stop : truncatedFloat value ≤ 0xdfff <;>
    unfold truncatedFloat at start stop <;> simp [lower, upper, start, stop]

private theorem normalizes_wrapped (value : Term)
    (converted : «double/1» (number value) = .ok value) :
    «codepoint/1» (number value) = «normalize_codepoint/1» value := by
  unfold «codepoint/1» number
  unfold number at converted
  simp [«is_number/1», «is_tuple/1», «tuple_size/1», «element/2», «==/2», converted, Term.true, Term.false]

private theorem wrapped_float_codepoint (value : Term.FiniteFloat) :
    «codepoint/1» (number (.float value)) = .ok (.integer (normalizedCodepoint value)) := by
  rw [normalizes_wrapped _ (by unfold «double/1» number; rfl), finite_codepoint_normalizes]

private theorem truncated_in_codepoint_range (value : Term.FiniteFloat) (h : validCodepointRange value) :
    0 ≤ truncatedFloat value ∧ truncatedFloat value < 0x110000 := by
  refine ⟨nonnegative_truncated_float value h.1, ?_⟩
  by_cases nonnegative : 0 ≤ value.toRat.num
  · have upperNum : value.toRat.num < (0x110000 : Int) * value.toRat.den := by
      simpa using (Rat.lt_iff value.toRat 0x110000).mp h.2
    unfold truncatedFloat
    rw [Int.tdiv_eq_ediv_of_nonneg nonnegative]
    exact (Int.ediv_lt_iff_lt_mul (Int.ofNat_lt.mpr value.toRat.den_pos)).mpr upperNum
  · rw [negative_fraction_truncates_to_zero value h.1 nonnegative]
    decide

theorem normalized_codepoint_is_scalar (value : Term.FiniteFloat) :
    0 ≤ normalizedCodepoint value ∧ scalar (normalizedCodepoint value).toNat := by
  unfold normalizedCodepoint
  by_cases range : validCodepointRange value
  · rw [ite_eq_left range]
    obtain ⟨low, high⟩ := truncated_in_codepoint_range value range
    by_cases surrogate : 0xd800 ≤ truncatedFloat value ∧ truncatedFloat value ≤ 0xdfff
    · rw [ite_eq_left surrogate]; unfold scalar; decide
    · rw [ite_eq_right surrogate]
      unfold scalar
      omega
  · rw [ite_eq_right range]; unfold scalar; decide

inductive ImplodeNumber where
  | finite (value : Term.FiniteFloat)
  | infinity (negative : Bool)

def ImplodeNumber.encode : ImplodeNumber → Term
  | .finite value => number (.float value)
  | .infinity negative => number (.atom (if negative then "negative_infinity" else "positive_infinity"))

def ImplodeNumber.scalarValue : ImplodeNumber → Nat
  | .finite value => (normalizedCodepoint value).toNat
  | .infinity _ => 0xfffd

private theorem normalizes_to_scalar (value : ImplodeNumber) :
    scalar value.scalarValue ∧ «codepoint/1» value.encode = .ok (.integer value.scalarValue) := by
  cases value with
  | finite value =>
    obtain ⟨nonnegative, valid⟩ := normalized_codepoint_is_scalar value
    exact ⟨valid, by
      simp only [ImplodeNumber.encode, ImplodeNumber.scalarValue, wrapped_float_codepoint,
        Int.toNat_of_nonneg nonnegative]⟩
  | infinity negative =>
    constructor
    · change scalar 0xfffd
      unfold scalar
      decide
    · cases negative <;> unfold ImplodeNumber.encode ImplodeNumber.scalarValue <;>
        rw [normalizes_wrapped _ (by unfold «double/1» number; rfl)] <;> rfl

inductive ScalarInputs : List Term → List Nat → Prop
  | nil : ScalarInputs [] []
  | cons {value : Term} {code : Nat} {rest : List Term} {codes : List Nat}
      (normalizes : «codepoint/1» value = .ok (.integer code))
      (tail : ScalarInputs rest codes) : ScalarInputs (value :: rest) (code :: codes)

inductive EncodedChunks : List Nat → List Term → Prop
  | nil : EncodedChunks [] []
  | cons {code : Nat} {codes : List Nat} {chunk : Term} {chunks : List Term}
      (produces : utf8Segment (.integer code) = .ok chunk)
      (tail : EncodedChunks codes chunks) : EncodedChunks (code :: codes) (chunk :: chunks)

theorem inputs_normalize (values : List ImplodeNumber) :
    ScalarInputs (values.map ImplodeNumber.encode) (values.map ImplodeNumber.scalarValue) := by
  induction values with
  | nil => exact .nil
  | cons value rest ih => exact .cons (normalizes_to_scalar value).2 ih

/-- Relates the UTF-8 bit sequence and the ordered pieces passed to iodata conversion. -/
inductive ChunkBits : List Term → List Bool → Prop
  | nil : ChunkBits [] []
  | cons {bytes rest : List Bool} {chunks : List Term}
      (aligned : bytes.length % 8 = 0) (tail : ChunkBits chunks rest) :
      ChunkBits (ofBits bytes :: chunks) (bytes ++ rest)

theorem utf8_sequence_has_chunks {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) :
    ∃ chunks, EncodedChunks values chunks ∧ ChunkBits chunks bits := by
  induction encoding with
  | empty => exact ⟨[], .nil, .nil⟩
  | cons encoded aligned _ _ ih =>
    obtain ⟨chunks, produced, bits⟩ := ih
    exact ⟨_ :: chunks, .cons encoded produced, .cons aligned bits⟩

theorem collects_valid_prefix {inputs : List Term} {codes : List Nat} {chunks : List Term}
    (normalized : ScalarInputs inputs codes) (encoded : EncodedChunks codes chunks)
    (suffix accumulator : List Term) :
    «implode_chunks/2» (Term.list (inputs ++ suffix)) (Term.list accumulator) =
      «implode_chunks/2» (Term.list suffix) (Term.list (chunks.reverse ++ accumulator)) := by
  induction normalized generalizing chunks accumulator with
  | nil => cases encoded; rfl
  | @cons value code rest codes normalizes tail ih =>
    cases encoded with
    | @cons _ _ chunk remaining produces encodedRest =>
      change «implode_chunks/2» (.cons value (Term.list (rest ++ suffix))) (Term.list accumulator) = _
      rw [«implode_chunks/2».eq_def]
      change («codepoint/1» value >>= _) = _
      rw [normalizes, Lynx.Except.ok_bind]
      change (utf8Segment (.integer code) >>= _) = _
      rw [produces, Lynx.Except.ok_bind]
      simpa only [Term.list, List.reverse_cons, List.append_assoc, List.singleton_append] using
        ih encodedRest (chunk :: accumulator)

private theorem reverses_chunks (chunks : List Term) (tail : List Term) :
    Erlang.lists.«reverse/2» (Term.list chunks) (Term.list tail) =
      .ok (Term.list (chunks.reverse ++ tail)) := by
  induction chunks generalizing tail with
  | nil => rfl
  | cons first rest ih =>
    simpa only [Term.list, Erlang.lists.«reverse/2», List.reverse_cons, List.append_assoc,
      List.singleton_append] using ih (first :: tail)

def chunksResult (chunks : List Term) : Term := .tuple #[.atom "ok", Term.list chunks]

theorem returns_ordered_chunks {inputs : List Term} {codes : List Nat} {chunks : List Term}
    (normalized : ScalarInputs inputs codes) (encoded : EncodedChunks codes chunks) :
    «implode_chunks/1» (Term.list inputs) = .ok (chunksResult chunks) := by
  unfold «implode_chunks/1»
  have collected := collects_valid_prefix normalized encoded [] []
  simp only [List.append_nil, Term.list] at collected
  rw [collected, «implode_chunks/2».eq_def]
  change (Erlang.lists.«reverse/2» (Term.list chunks.reverse) (Term.list []) >>= _) = _
  rw [reverses_chunks]
  simp [chunksResult]

theorem wrapped_numbers_produce_utf8 (values : List ImplodeNumber) :
    ∃ bits chunks, Utf8Sequence (values.map ImplodeNumber.scalarValue) bits ∧ ChunkBits chunks bits ∧
      «implode_chunks/1» (Term.list (values.map ImplodeNumber.encode)) = .ok (chunksResult chunks) := by
  obtain ⟨bits, encoding⟩ := utf8_sequence_exists (values.map ImplodeNumber.scalarValue) (by
    intro code member
    obtain ⟨value, _, rfl⟩ := List.mem_map.mp member
    exact (normalizes_to_scalar value).1)
  obtain ⟨chunks, produced, aligned⟩ := utf8_sequence_has_chunks encoding
  exact ⟨bits, chunks, encoding, aligned, returns_ordered_chunks (inputs_normalize values) produced⟩

theorem first_invalid_codepoint {inputs : List Term} {codes : List Nat} {chunks : List Term}
    (normalized : ScalarInputs inputs codes) (encoded : EncodedChunks codes chunks)
    (invalidValue : Term) (rest : List Term) (invalid : «codepoint/1» invalidValue = .ok (.atom "invalid")) :
    «implode_chunks/1» (Term.list (inputs ++ invalidValue :: rest)) =
      .ok (.tuple #[.atom "invalid", invalidValue]) := by
  unfold «implode_chunks/1»
  rw [show Term.nil = Term.list [] from rfl, collects_valid_prefix normalized encoded (invalidValue :: rest) []]
  change «implode_chunks/2» (.cons invalidValue (Term.list rest)) _ = _
  rw [«implode_chunks/2».eq_def]
  change («codepoint/1» invalidValue >>= _) = _
  rw [invalid]
  rfl

private def fixtureNumbers : List ImplodeNumber :=
  [.finite ⟨false, 1029, 70368744177664⟩, .finite ⟨false, 1030, 3726025004207309⟩,
   .finite ⟨false, 1038, 3096224743817216⟩, .infinity false, .finite ⟨true, 1022, 0⟩,
   .finite ⟨false, 1039, 4327677766926336⟩]

private def fixtureChunks : List Term :=
  [binaryKey ⟨#[65]⟩, binaryKey ⟨#[195, 169]⟩, binaryKey ⟨#[239, 191, 189]⟩,
   binaryKey ⟨#[239, 191, 189]⟩, binaryKey ⟨#[0]⟩, binaryKey ⟨#[240, 159, 152, 128]⟩]

theorem implode_chunks_law : «implode_builds_ordered_utf8_chunks:ensures/0» = .ok Term.true := by
  have fixtureScalars : fixtureNumbers.map ImplodeNumber.scalarValue = [65, 233, 65533, 65533, 0, 128512] :=
    by decide +kernel
  have encoded : EncodedChunks [65, 233, 65533, 65533, 0, 128512] fixtureChunks :=
    .cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))))
  rw [← fixtureScalars] at encoded
  unfold «implode_builds_ordered_utf8_chunks:ensures/0»
  change («implode_chunks/1» (Term.list (fixtureNumbers.map ImplodeNumber.encode)) >>= _) = _
  rw [returns_ordered_chunks (inputs_normalize fixtureNumbers) encoded]
  rfl

theorem implode_first_invalid_law (later : Term) :
    «implode_reports_the_first_invalid_value:ensures/1» later = .ok Term.true := by
  let initial := ImplodeNumber.finite ⟨false, 1029, 70368744177664⟩
  let nan := number (.atom "nan")
  have normalizes : ScalarInputs [initial.encode] [65] := by
    have code : initial.scalarValue = 65 := by decide +kernel
    exact .cons (code ▸ (normalizes_to_scalar initial).2) .nil
  have encoded : EncodedChunks [65] [binaryKey ⟨#[65]⟩] := .cons rfl .nil
  have invalid : «codepoint/1» nan = .ok (.atom "invalid") := by
    unfold nan
    rw [normalizes_wrapped _ (by unfold «double/1» number; rfl)]
    rfl
  unfold «implode_reports_the_first_invalid_value:ensures/1»
  change («implode_chunks/1» (Term.list ([initial.encode] ++ nan :: [later])) >>= _) = _
  rw [first_invalid_codepoint normalizes encoded nan [later] invalid]
  simp [«=:=/2», nan, number]

end Elixir.BeamJQ.ValueLawsTest
