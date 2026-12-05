module

public import Explode
public import ValueHelpers

@[expose] public section

namespace Elixir.BeamJQ.ValueLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Value
open Erlang.erlang

def jqLength (count : Nat) : Term :=
  .tuple #[.atom "ok", .tuple #[.atom "number", .integer count]]

theorem count_utf8_scalars {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) (count : Int) :
    «codepoints/2» (ofBits bits) (.integer count) = .ok (.integer (count + values.length)) := by
  induction encoding generalizing count with
  | empty =>
    rw [«codepoints/2»]
    simp [matchEnd_bits]
  | @cons value values character rest _ _ matched suffix ih =>
    have nonempty : character ++ rest ≠ [] := by
      intro empty
      rw [empty, empty_utf8] at matched
      contradiction
    have continuing : matchEnd (ofBits (character ++ rest)) = false := by
      rw [matchEnd_bits]
      exact Bool.eq_false_iff.mpr (fun same => nonempty (List.eq_nil_of_length_eq_zero (beq_iff_eq.mp same)))
    have tailAligned : matchTail (ofBits rest) (.atom "all") 8 = true := by
      simp only [matchTail, ofBits, pack_bitSize]
      simp [utf8_sequence_aligned suffix]
    rw [«codepoints/2»]
    simp [continuing, matched, extract, tailAligned, «+/2_integers», ih, Int.natCast_succ] <;> omega

theorem string_length_counts_utf8_scalars {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) :
    Elixir.BeamJQ.Value.«length/1» (ofBits bits) = .ok (jqLength values.length) := by
  have count := count_utf8_scalars encoding 0
  rw [utf8_sequence_binary encoding] at count
  rw [utf8_sequence_binary encoding, Elixir.BeamJQ.Value.«length/1»]
  simp [«is_list/1», count, Term.false, jqLength]

theorem length_agrees_with_explode {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) :
    Elixir.BeamJQ.Value.«length/1» (ofBits bits) = .ok (jqLength values.length) ∧
      «explode/1» (ofBits bits) = .ok (explodeResult values) ∧
      Erlang.erlang.«length/1» (codepointTerms values) = .ok (.integer values.length) := by
  refine ⟨string_length_counts_utf8_scalars encoding, explode_decodes_sequence encoding, ?_⟩
  simpa only [codepointTerms, List.length_map] using
    proper_list_length (values.map fun (value : Nat) => .tuple #[.atom "number", .integer value])

theorem string_length_law (codepoint : Term)
    (required : «length_matches_exploded_scalars:requires/1» codepoint = .ok Term.true) :
    «length_matches_exploded_scalars:ensures/1» codepoint = .ok Term.true := by
  unfold «length_matches_exploded_scalars:requires/1» at required
  cases codepoint <;> simp [«is_integer/1», Term.true, Term.false] at required
  rename_i value
  obtain ⟨nonnegative, bounded, outsideSurrogates⟩ := required
  obtain ⟨value, rfl⟩ := Int.eq_ofNat_of_zero_le nonnegative
  have inRange : value ≤ 0x10ffff := Int.ofNat_le.mp bounded
  have unicode : value < 0xd800 ∨ 0xdfff < value := by
    by_cases lower : value < 0xd800
    · exact Or.inl lower
    · exact Or.inr (Int.ofNat_lt.mp (outsideSurrogates (Int.ofNat_le.mpr (Nat.le_of_not_lt lower))))
  obtain ⟨bits, encoded, aligned, matched⟩ := matchUtf8_construct value [] inRange unicode
  have sequence : Utf8Sequence [value] bits := by
    simpa only [List.append_nil] using Utf8Sequence.cons encoded aligned matched Utf8Sequence.empty
  obtain ⟨lengthValue, decoded, count⟩ := length_agrees_with_explode sequence
  unfold «length_matches_exploded_scalars:ensures/1»
  simp [encoded, decoded, lengthValue, count, explodeResult, jqLength, «=:=/2»]

def objectTerm (fields order : Term) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.BeamJQ.Object"),
    (.atom "fields", fields), (.atom "reverse_keys", order)]

theorem ordered_object_length_law (fields order : Term)
    (required : «object_length_counts_stored_fields:requires/2» fields order = .ok Term.true) :
    «object_length_counts_stored_fields:ensures/2» fields order = .ok Term.true := by
  unfold «object_length_counts_stored_fields:requires/2» at required
  cases fields <;> simp [«is_map/1», Term.true, Term.false] at required
  simp [«object_length_counts_stored_fields:ensures/2», Elixir.BeamJQ.Value.«length/1», «is_list/1»,
    Elixir.BeamJQ.Object.«fields/1», Term.getMapKeys, «map_size/1», «=:=/2», Term.true, Term.false]

def binaryKey (bytes : ByteArray) : Term := .bitstring bytes 0 (valid_aligned bytes)

def objectEntries (entries : List (ByteArray × Term)) : List (Term × Term) :=
  entries.map fun entry => (binaryKey entry.1, entry.2)

def sameKey (a b : Term) : Bool := Term.equalExact (a.fuel b) a b

private theorem same_binary_key (a b : ByteArray) :
    sameKey (binaryKey a) (binaryKey b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [sameKey, binaryKey, Term.equalExact_iff, Term.binary_compareExact_eq, beq_iff_eq]

private theorem deduplicates_binary_keys (keys : List ByteArray) :
    (keys.map binaryKey).eraseDupsBy sameKey = keys.eraseDups.map binaryKey := by
  cases keys with
  | nil => rfl
  | cons key rest =>
    rw [List.map_cons, List.eraseDupsBy_cons, List.eraseDups_cons, List.filter_map, List.map_cons]
    simp only [Function.comp_def, same_binary_key, Bool.decide_eq_false]
    rw [deduplicates_binary_keys]
termination_by keys.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem distinct_key_count (entries : List (ByteArray × Term)) :
    «map_size/1» (.map (objectEntries entries)) =
      .ok (.integer (entries.map Prod.fst).eraseDups.length) := by
  have keys : (objectEntries entries).map Prod.fst = (entries.map Prod.fst).map binaryKey := by
    simp [objectEntries, List.map_map, Function.comp_def]
  unfold «map_size/1»
  change Except.ok (Term.integer ((objectEntries entries).map Prod.fst |>.eraseDupsBy sameKey).length) = _
  rw [keys, deduplicates_binary_keys, List.length_map]

theorem counts_distinct_object_keys (entries : List (ByteArray × Term)) (order : Term) :
    Elixir.BeamJQ.Value.«length/1» (objectTerm (.map (objectEntries entries)) order) =
      .ok (jqLength (entries.map Prod.fst).eraseDups.length) := by
  simp [Elixir.BeamJQ.Value.«length/1», objectTerm, «is_list/1», Term.false,
    Elixir.BeamJQ.Object.«fields/1», Term.getMapKeys, distinct_key_count, jqLength]

theorem counts_distinct_plain_object_keys (entries : List (ByteArray × Term)) :
    Elixir.BeamJQ.Value.«length/1» (.map (objectEntries entries)) =
      .ok (jqLength (entries.map Prod.fst).eraseDups.length) := by
  have absent : (objectEntries entries).find? (fun entry =>
      Term.equalExact ((Term.atom "__struct__").fuel entry.1) (.atom "__struct__") entry.1) = none := by
    apply List.find?_eq_none.mpr
    intro entry member
    obtain ⟨⟨bytes, value⟩, _, rfl⟩ := List.mem_map.mp member
    have incompatible : Term.compareExact ((Term.atom "__struct__").fuel (binaryKey bytes))
        (.atom "__struct__") (binaryKey bytes) ≠ .eq := by
      rw [Term.compareExact_step]
      simp [binaryKey, Term.Compare.compareStep]
    simp [incompatible]
  have fields : Term.getMapKeys [.atom "__struct__", .atom "fields"] (.map (objectEntries entries)) = [] := by
    simp only [Term.getMapKeys, List.mapM, List.mapM.loop, Bind.bind, absent]
    rfl
  simp [Elixir.BeamJQ.Value.«length/1», «is_list/1», Term.false,
    Elixir.BeamJQ.Object.«fields/1», fields, distinct_key_count, jqLength]

private theorem deduplicated_keys_nodup (keys : List ByteArray) : keys.eraseDups.Nodup := by
  cases keys with
  | nil => simp
  | cons key rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, deduplicated_keys_nodup _⟩
    intro duplicate
    have inFilter := List.mem_eraseDups.mp duplicate
    simpa using (List.mem_filter.mp inFilter).2
termination_by keys.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem shadowing_a_field_preserves_length (entries : List (ByteArray × Term)) (key : ByteArray)
    (value order : Term) (present : key ∈ entries.map Prod.fst) :
    Elixir.BeamJQ.Value.«length/1» (objectTerm (.map (objectEntries ((key, value) :: entries))) order) =
      Elixir.BeamJQ.Value.«length/1» (objectTerm (.map (objectEntries entries)) order) := by
  rw [counts_distinct_object_keys, counts_distinct_object_keys, List.map_cons]
  let keys := entries.map Prod.fst
  have same : (key :: keys).eraseDups.Perm keys.eraseDups :=
    (List.perm_ext_iff_of_nodup (deduplicated_keys_nodup _) (deduplicated_keys_nodup _)).mpr (by
      intro other
      simp only [List.mem_eraseDups, List.mem_cons]
      exact ⟨fun found => found.elim (fun equal => equal ▸ present) id, Or.inr⟩)
  rw [show keys = entries.map Prod.fst from rfl] at same
  rw [same.length_eq]

end Elixir.BeamJQ.ValueLawsTest
