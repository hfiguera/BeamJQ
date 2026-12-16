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
    (nonInteger : «is_integer/1» value = .ok Term.false)
    (converted : «double/1» (number value) = .ok value) :
    «codepoint/1» (number value) = «normalize_codepoint/1» value := by
  unfold «codepoint/1» number
  unfold number at converted
  simp [«is_number/1», «is_tuple/1», «tuple_size/1», «element/2», «==/2», converted, nonInteger, Term.true, Term.false]

private theorem wrapped_float_codepoint (value : Term.FiniteFloat) :
    «codepoint/1» (number (.float value)) = .ok (.integer (normalizedCodepoint value)) := by
  rw [normalizes_wrapped _ (by rfl) (by unfold «double/1» number; rfl), finite_codepoint_normalizes]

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
        rw [normalizes_wrapped _ (by rfl) (by unfold «double/1» number; rfl)] <;> rfl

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

theorem ChunkBits.aligned {chunks : List Term} {bits : List Bool} (encoding : ChunkBits chunks bits) :
    bits.length % 8 = 0 := by
  induction encoding with
  | nil => rfl
  | cons head tail ih => exact alignment_append head ih

theorem iodata_joins_ordered_utf8_chunks {chunks : List Term} {bits : List Bool}
    (encoding : ChunkBits chunks bits) :
    «iolist_to_binary/1» (Term.list chunks) = .ok (ofBits bits) := by
  induction encoding with
  | nil => rw [empty_binary]; exact iolist_to_binary_nil
  | @cons bytes rest chunks head tail ih =>
    rw [byte_aligned_term rest tail.aligned] at ih
    rw [Term.list, byte_aligned_term bytes head, byte_aligned_term _ (alignment_append head tail.aligned),
      pack_append_aligned head tail.aligned]
    exact iolist_to_binary_join _ _ _ _ (iolist_to_binary_binary _) ih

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

def imploded (value : Term) : Term := .tuple #[.atom "ok", value]

theorem implode_joins_a_successful_chunk_result (inputs chunks : List Term) (output : Term)
    (collected : «implode_chunks/1» (Term.list inputs) = .ok (chunksResult chunks))
    (joined : «iolist_to_binary/1» (Term.list chunks) = .ok output) :
    «implode/1» (.tuple #[.atom "array", Term.list inputs]) = .ok (imploded output) := by
  rw [«implode/1»]
  cases inputs <;>
    simp [«implode/1», «is_list/1», Term.list, collected, chunksResult, joined, imploded]

theorem implode_encodes_normalized_scalars (values : List ImplodeNumber) :
    ∃ bits, Utf8Sequence (values.map ImplodeNumber.scalarValue) bits ∧
      «implode/1» (.tuple #[.atom "array", Term.list (values.map ImplodeNumber.encode)]) =
        .ok (imploded (ofBits bits)) := by
  obtain ⟨bits, chunks, sequence, encoding, collected⟩ := wrapped_numbers_produce_utf8 values
  exact ⟨bits, sequence, implode_joins_a_successful_chunk_result _ _ _ collected
    (iodata_joins_ordered_utf8_chunks encoding)⟩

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

private def fixtureNumbers (negative : Bool) : List ImplodeNumber :=
  [.finite ⟨false, 1029, 70368744177664⟩, .finite ⟨false, 1030, 3726025004207309⟩,
   .finite ⟨false, 1038, 3096224743817216⟩, .infinity negative, .finite ⟨true, 1022, 0⟩,
   .finite ⟨false, 1039, 4327677766926336⟩]

private def fixtureChunks : List Term :=
  [binaryKey ⟨#[65]⟩, binaryKey ⟨#[195, 169]⟩, binaryKey ⟨#[239, 191, 189]⟩,
   binaryKey ⟨#[239, 191, 189]⟩, binaryKey ⟨#[0]⟩, binaryKey ⟨#[240, 159, 152, 128]⟩]

theorem implode_chunks_law (negative : Bool) : «implode_builds_ordered_utf8_chunks:ensures/1» (.atom (if negative then "negative_infinity" else "positive_infinity")) = .ok Term.true := by
  have fixtureScalars : (fixtureNumbers negative).map ImplodeNumber.scalarValue = [65, 233, 65533, 65533, 0, 128512] :=
    by cases negative <;> decide +kernel
  have encoded : EncodedChunks [65, 233, 65533, 65533, 0, 128512] fixtureChunks :=
    .cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))))
  rw [← fixtureScalars] at encoded
  unfold «implode_builds_ordered_utf8_chunks:ensures/1»
  change («implode_chunks/1» (Term.list ((fixtureNumbers negative).map ImplodeNumber.encode)) >>= _) = _
  all_goals rw [returns_ordered_chunks (inputs_normalize (fixtureNumbers negative)) encoded]
  all_goals rfl

private theorem join_byte_arrays (chunks : List ByteArray) :
    «iolist_to_binary/1» (Term.list (chunks.map binaryKey)) =
      .ok (binaryKey (chunks.foldr (· ++ ·) ⟨#[]⟩)) := by
  induction chunks with
  | nil => exact iolist_to_binary_nil
  | cons head tail ih =>
    exact iolist_to_binary_join _ _ _ _ (iolist_to_binary_binary head) ih

private theorem join_fixture_chunks :
    «iolist_to_binary/1» (Term.list fixtureChunks) =
      .ok (binaryKey ⟨#[65, 195, 169, 239, 191, 189, 239, 191, 189, 0, 240, 159, 152, 128]⟩) :=
  join_byte_arrays [⟨#[65]⟩, ⟨#[195, 169]⟩, ⟨#[239, 191, 189]⟩, ⟨#[239, 191, 189]⟩, ⟨#[0]⟩, ⟨#[240, 159, 152, 128]⟩]

theorem implode_join_law (tagged : Bool) : «implode_joins_the_utf8_chunks_in_input_order:ensures/1» (if tagged then Term.true else Term.false) = .ok Term.true := by
  have fixtureScalars : (fixtureNumbers false).map ImplodeNumber.scalarValue = [65, 233, 65533, 65533, 0, 128512] :=
    by decide +kernel
  have encoded : EncodedChunks [65, 233, 65533, 65533, 0, 128512] fixtureChunks :=
    .cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))))
  rw [← fixtureScalars] at encoded
  have joined := implode_joins_a_successful_chunk_result _ _ _ (returns_ordered_chunks (inputs_normalize (fixtureNumbers false)) encoded)
    join_fixture_chunks
  have raw := joined
  rw [«implode/1».eq_def] at raw
  change «implode/1» (Term.list ((fixtureNumbers false).map ImplodeNumber.encode)) = _ at raw
  cases tagged
  · change («implode/1» (Term.list ((fixtureNumbers false).map ImplodeNumber.encode)) >>= _) = _
    rw [raw, Lynx.Except.ok_bind]
    exact «=:=/2_self» _
  · change («implode/1» (.tuple #[.atom "array", Term.list ((fixtureNumbers false).map ImplodeNumber.encode)]) >>= _) = _
    rw [joined, Lynx.Except.ok_bind]
    exact «=:=/2_self» _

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
    rw [normalizes_wrapped _ (by rfl) (by unfold «double/1» number; rfl)]
    rfl
  unfold «implode_reports_the_first_invalid_value:ensures/1»
  change («implode_chunks/1» (Term.list ([initial.encode] ++ nan :: [later])) >>= _) = _
  rw [first_invalid_codepoint normalizes encoded nan [later] invalid]
  simp [«=:=/2», nan, number]

end Elixir.BeamJQ.ValueLawsTest
