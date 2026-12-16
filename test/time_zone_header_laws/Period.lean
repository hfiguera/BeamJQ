module

public import Header
public import Lynx.Modules.Erlang.binary
import Init.Data.ByteArray.Lemmas

@[expose] public section

namespace Elixir.BeamJQ.TimeZoneLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.TimeZone
open Erlang.erlang

def nameBytes (bytes : List UInt8) : Term :=
  .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

def offsetValue (raw : UInt32) : Int :=
  if raw.toNat < 2 ^ 31 then raw.toNat else (raw.toNat : Int) - 2 ^ 32

private theorem signed_offset_field (raw : UInt32) (tail : List Bool) :
    matchInteger (ofBits (integerBits raw.toNat 32 false ++ tail)) (.integer 32) 1 true false =
      some (.integer (offsetValue raw), ofBits tail) := by
  simp only [matchInteger, ofBits, pack_toBits]
  have fits := Nat.mod_eq_of_lt raw.toNat_lt
  simp [integerBits_length, decodeInteger_integerBits, fits, offsetValue]
  by_cases high : 2 ^ 31 ≤ raw.toNat <;> simp_all <;> omega

private theorem names_byte_size (bytes : List UInt8) :
    «byte_size/1» (nameBytes bytes) = .ok (.integer bytes.length) := by
  simp [nameBytes, «byte_size/1», ByteArray.size]

private theorem name_suffix (preceding suffix : List UInt8) :
    «binary_part/3» (nameBytes (preceding ++ suffix)) (.integer preceding.length) (.integer suffix.length) =
      .ok (nameBytes suffix) := by
  let left : ByteArray := ⟨preceding.toArray⟩
  let right : ByteArray := ⟨suffix.toArray⟩
  have lsize : left.size = preceding.length := by simp [left, ByteArray.size]
  have rsize : right.size = suffix.length := by simp [right, ByteArray.size]
  have appendBytes : (⟨(preceding ++ suffix).toArray⟩ : ByteArray) = left ++ right := by
    apply ByteArray.ext
    simp [left, right, List.append_toArray]
  have prefixFits : (left.size : Int) ≤ (left.size : Int) + (right.size : Int) := by omega
  have leftNonnegative : 0 ≤ (left.size : Int) := by omega
  have rightNonnegative : ¬ (right.size : Int) < 0 := by omega
  simp only [nameBytes, appendBytes, ← lsize, ← rsize]
  change «binary_part/3» (.bitstring (left ++ right) 0 (valid_aligned _)) (.integer left.size)
      (.integer right.size) = .ok (.bitstring right 0 (valid_aligned _))
  simp only [«binary_part/3», rightNonnegative, ↓reduceIte, leftNonnegative, prefixFits,
    ByteArray.size_append, Int.natCast_add, Int.le_refl, and_self]
  have sliced : (left ++ right).extract left.size (left.size + right.size) = right :=
    ByteArray.extract_append_eq_right rfl rfl
  simp only [← Int.natCast_add, Int.toNat_natCast, sliced]

theorem period_record_decodes_offset_and_name
    (raw : UInt32) (dst name : UInt8) (position : Nat)
    {beforeRecord afterRecord : List Bool} {beforeName label afterName : List UInt8}
    (positionWidth : beforeRecord.length = position * 8) (tailAligned : afterRecord.length % 8 = 0)
    (namePosition : beforeName.length = name.toNat) (terminator : 0 ∉ label) :
    «period_record/3»
      (ofBits (beforeRecord ++ (integerBits raw.toNat 32 false ++ (integerBits dst.toNat 8 false ++
        (integerBits name.toNat 8 false ++ afterRecord)))))
      (nameBytes (beforeName ++ label ++ 0 :: afterName)) (.integer position) =
      .ok (.tuple #[.integer (offsetValue raw), nameBytes label]) := by
  have size := names_byte_size (beforeName ++ label ++ 0 :: afterName)
  have inBounds : (name.toNat : Int) < ((beforeName ++ label ++ 0 :: afterName).length : Int) := by
    simp only [List.length_append, List.length_cons]
    omega
  have part := name_suffix beforeName (label ++ 0 :: afterName)
  have parts : Erlang.binary.«split/2» (nameBytes (label ++ 0 :: afterName)) (nameBytes [0]) =
      .ok (Term.list [nameBytes label, nameBytes afterName]) :=
    Erlang.binary.split_first 0 label afterName terminator
  have subtract : ((beforeName ++ label ++ 0 :: afterName).length : Int) - (name.toNat : Int) =
      ((label ++ 0 :: afterName).length : Int) := by
    simp only [List.length_append, List.length_cons]
    omega
  simp only [«period_record/3», match_aligned_prefix position positionWidth, extract, signed_offset_field,
    match_uint8_field, match_aligned_suffix tailAligned, size, Lynx.Except.ok_bind, «</2_integers»,
    ite_eq_left inBounds, Lynx.Except.tryWith_ok, Lynx.Except.pure_eq_ok, Lynx.Except.guard_ok, Term.true,
    «-/2_integers», subtract]
  rw [← namePosition, List.append_assoc, part, Lynx.Except.ok_bind]
  change (Erlang.binary.«split/2» (nameBytes (label ++ 0 :: afterName)) (nameBytes [0]) >>= _) = _
  rw [parts, Lynx.Except.ok_bind]
  rfl

theorem read_period_splits_the_data_sections
    (counts : HeaderCounts) (width : Nat) (timestamp : Term) (record : Int)
    {times indices records names unused : List Bool}
    (timeWidth : times.length = (counts.transitions.toNat * width) * 8)
    (indexWidth : indices.length = counts.transitions.toNat * 8)
    (recordWidth : records.length = (counts.types.toNat * 6) * 8)
    (nameWidth : names.length = counts.abbreviations.toNat * 8)
    (aligned : unused.length % 8 = 0)
    (selected : «find_index/5» (ofBits times) (ofBits indices) (.integer (width * 8 : Nat)) timestamp
      (.integer 0) = .ok (.integer record)) :
    «read_period/3»
      (decodedBlock counts (times ++ (indices ++ (records ++ (names ++ unused)))))
      (.integer width) timestamp =
      «period_record/3» (ofBits records) (ofBits names) (.integer (record * 6)) := by
  have recordMatch :
      matchBinary (ofBits (records ++ (names ++ unused))) (.integer ((counts.types.toNat : Int) * 6)) 8 =
        some (ofBits records, ofBits (names ++ unused)) := by
    simpa only [Int.natCast_mul, Int.cast_ofNat_Int] using match_aligned_prefix _ recordWidth
  have selected' :
      «find_index/5» (ofBits times) (ofBits indices) (.integer ((width : Int) * 8)) timestamp
        (.integer 0) = .ok (.integer record) := by
    simpa only [Int.natCast_mul, Int.cast_ofNat_Int] using selected
  simp only [«read_period/3», decodedBlock, countsTerm, «*/2_integers», Lynx.Except.ok_bind,
    ← Int.natCast_mul, match_aligned_prefix _ timeWidth, match_aligned_prefix _ indexWidth,
    recordMatch, match_aligned_prefix _ nameWidth, extract, match_aligned_suffix aligned, selected']

theorem short_data_block_law (timestamp : Term) :
    «tzif_block_with_a_missing_record_falls_back_to_utc:ensures/1» timestamp = .ok Term.true := by
  rfl

end Elixir.BeamJQ.TimeZoneLawsTest
