module

public import Elixir.BeamJQ.TimeZoneLawsTest
public import Elixir.BeamJQ.TimeZone

@[expose] public section

namespace Elixir.BeamJQ.TimeZoneLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.TimeZone
open Erlang.erlang

structure HeaderCounts where
  ut : UInt32
  standard : UInt32
  leap : UInt32
  transitions : UInt32
  types : UInt32
  abbreviations : UInt32

def countsTerm (counts : HeaderCounts) : Term :=
  .tuple #[.integer counts.ut.toNat, .integer counts.standard.toNat, .integer counts.leap.toNat,
    .integer counts.transitions.toNat, .integer counts.types.toNat, .integer counts.abbreviations.toNat]

def countBytes (counts : HeaderCounts) (width : Nat) : Nat :=
  counts.transitions.toNat * (width + 1) + counts.types.toNat * 6 + counts.abbreviations.toNat +
    counts.leap.toNat * (width + 4) + counts.standard.toNat + counts.ut.toNat

def encodedCounts (counts : HeaderCounts) (payload : List Bool) : List Bool :=
  integerBits counts.ut.toNat 32 false ++
  integerBits counts.standard.toNat 32 false ++
  integerBits counts.leap.toNat 32 false ++
  integerBits counts.transitions.toNat 32 false ++
  integerBits counts.types.toNat 32 false ++
  integerBits counts.abbreviations.toNat 32 false ++ payload

def headerPayload (version : UInt8) (reserved : List Bool) (counts : HeaderCounts)
    (payload : List Bool) : List Bool :=
  integerBits (0x545A6966 : Int) 32 false ++ integerBits version.toNat 8 false ++
    reserved ++ encodedCounts counts payload

private theorem match_unsigned_field {width value : Nat} (bounded : value < 2 ^ width)
    (tail : List Bool) :
    matchInteger (ofBits (integerBits value width false ++ tail)) (.integer width) 1 false false =
      some (.integer value, ofBits tail) := by
  have matched := matchInteger_prefix (integerBits value width false) tail
  simpa [decodeInteger_integerBits, Nat.mod_eq_of_lt bounded] using matched

private theorem match_uint32_field (value : UInt32) (tail : List Bool) :
    matchInteger (ofBits (integerBits value.toNat 32 false ++ tail)) (.integer 32) 1 false false =
      some (.integer value.toNat, ofBits tail) :=
  match_unsigned_field value.toNat_lt tail

private theorem match_uint8_field (value : UInt8) (tail : List Bool) :
    matchInteger (ofBits (integerBits value.toNat 8 false ++ tail)) (.integer 8) 1 false false =
      some (.integer value.toNat, ofBits tail) :=
  match_unsigned_field value.toNat_lt tail

private theorem match_magic_field (tail : List Bool) :
    matchInteger (ofBits (integerBits (0x545A6966 : Int) 32 false ++ tail)) (.integer 32) 1 false false =
      some (.integer 0x545A6966, ofBits tail) :=
  match_unsigned_field (by decide) tail

private theorem match_aligned_prefix (bytes : Nat) {head payload : List Bool} (sized : head.length = bytes * 8) :
    matchBinary (ofBits (head ++ payload)) (.integer bytes) 8 = some (ofBits head, ofBits payload) := by
  simp only [matchBinary, ofBits, pack_toBits]
  simp [← sized]

private theorem match_aligned_suffix {bits : List Bool} (aligned : bits.length % 8 = 0) :
    matchTail (ofBits bits) (.atom "all") 8 = true := by
  change (bitSize (pack bits) _ % 8 == 0) = true
  rw [pack_bitSize, aligned]
  rfl

def decodedBlock (counts : HeaderCounts) (payload : List Bool) : Term :=
  .tuple #[countsTerm counts, ofBits payload]

theorem header_decodes_unsigned_counts (version : UInt8) (counts : HeaderCounts)
    {reserved payload : List Bool} (reservedWidth : reserved.length = 120)
    (aligned : payload.length % 8 = 0) :
    «header/1» (ofBits (headerPayload version reserved counts payload)) =
      .ok (.tuple #[.atom "ok", decodedBlock counts payload]) := by
  have skip :
      matchBinary (ofBits (reserved ++ encodedCounts counts payload)) (.integer 15) 8 =
        some (ofBits reserved, ofBits (encodedCounts counts payload)) :=
    match_aligned_prefix 15 reservedWidth
  simp only [headerPayload, «header/1», match_magic_field, match_uint8_field, extract, skip, List.append_assoc]
  simp only [encodedCounts, match_uint32_field, match_aligned_suffix aligned,
    decodedBlock, countsTerm, Lynx.Except.pure_eq_ok, List.append_assoc]

theorem block_size_counts_every_section (counts : HeaderCounts) (width : Nat) :
    «block_size/2» (countsTerm counts) (.integer width) = .ok (.integer (countBytes counts width)) := by
  simp [«block_size/2», countsTerm, countBytes]

theorem empty_header_law (dispatch : Lynx.Dispatcher) :
    «empty_tzif_data_has_no_header:ensures/0» dispatch = .ok Term.true := by
  rfl

end Elixir.BeamJQ.TimeZoneLawsTest
