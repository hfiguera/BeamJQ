module

public import Header

@[expose] public section

namespace Elixir.BeamJQ.TimeZoneLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.TimeZone

private theorem header_aligned {version : UInt8} {counts : HeaderCounts} {reserved payload : List Bool}
    (reservedWidth : reserved.length = 120) (aligned : payload.length % 8 = 0) :
    (headerPayload version reserved counts payload).length % 8 = 0 := by
  simp [headerPayload, encodedCounts, List.length_append, reservedWidth, Nat.add_mod, aligned]

private theorem encoding_tail_aligned {counts : HeaderCounts} {reserved payload : List Bool}
    (reservedWidth : reserved.length = 120) (aligned : payload.length % 8 = 0) :
    (reserved ++ encodedCounts counts payload).length % 8 = 0 := by
  simp [encodedCounts, List.length_append, reservedWidth, Nat.add_mod, aligned]

abbrev usesWideBlock (version : UInt8) : Prop :=
  version.toNat = 50 ∨ version.toNat = 51 ∨ version.toNat = 52

private theorem version_guard (version : UInt8) :
    Term.isMember (.integer version.toNat) [.integer 50, .integer 51, .integer 52] =
      if usesWideBlock version then Term.true else Term.false := by
  unfold usesWideBlock
  have a : (version.toNat : Int) = 50 ↔ version.toNat = 50 := Int.ofNat_inj
  have b : (version.toNat : Int) = 51 ↔ version.toNat = 51 := Int.ofNat_inj
  have c : (version.toNat : Int) = 52 ↔ version.toNat = 52 := Int.ofNat_inj
  simp only [Term.isMember_cons, Term.isMember_nil, Term.compareExact_integers, Int.compare_eq_eq, a, b, c]
  split
  · simp_all [Term.true]
  · by_cases hit : version.toNat = 51 <;> simp_all [Term.true, Term.false]

theorem time_block_uses_legacy_payload (dispatch : Lynx.Dispatcher) (version : UInt8)
    (counts : HeaderCounts) {reserved payload : List Bool}
    (reservedWidth : reserved.length = 120) (aligned : payload.length % 8 = 0)
    (legacy : ¬ usesWideBlock version) :
    «time_block/1» dispatch (ofBits (headerPayload version reserved counts payload)) =
      .ok (.tuple #[.atom "ok", decodedBlock counts payload, .integer 4]) := by
  have header := header_decodes_unsigned_counts version counts reservedWidth aligned
  simp only [headerPayload, List.append_assoc] at header ⊢
  have tailMatch : matchTail (ofBits (reserved ++ encodedCounts counts payload)) (.atom "all") 8 = true :=
    match_aligned_suffix (encoding_tail_aligned reservedWidth aligned)
  simp only [«time_block/1», match_magic_field, match_uint8_field, extract, tailMatch,
    version_guard, ite_eq_right legacy, Lynx.Except.guard_ok, Term.false, header, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok]
  rfl

theorem time_block_skips_legacy_payload (dispatch : Lynx.Dispatcher) (version nextVersion : UInt8)
    (counts wideCounts : HeaderCounts) {reserved nextReserved legacyBytes payload : List Bool}
    (reservedWidth : reserved.length = 120) (nextReservedWidth : nextReserved.length = 120)
    (skipWidth : legacyBytes.length = countBytes counts 4 * 8) (aligned : payload.length % 8 = 0)
    (wide : usesWideBlock version) :
    «time_block/1» dispatch
      (ofBits (headerPayload version reserved counts
        (legacyBytes ++ headerPayload nextVersion nextReserved wideCounts payload))) =
      .ok (.tuple #[.atom "ok", decodedBlock wideCounts payload, .integer 8]) := by
  let wideHeader := headerPayload nextVersion nextReserved wideCounts payload
  have wideAligned : wideHeader.length % 8 = 0 := header_aligned nextReservedWidth aligned
  have legacyAligned : (legacyBytes ++ wideHeader).length % 8 = 0 := by
    simp [List.length_append, Nat.add_mod, skipWidth, wideAligned]
  have header := header_decodes_unsigned_counts version counts reservedWidth legacyAligned
  have next := header_decodes_unsigned_counts nextVersion wideCounts nextReservedWidth aligned
  have discard := match_aligned_prefix (countBytes counts 4) (payload := wideHeader) skipWidth
  change «time_block/1» dispatch (ofBits (headerPayload version reserved counts (legacyBytes ++ wideHeader))) = _
  simp only [headerPayload, List.append_assoc] at header ⊢
  have tailMatch :
      matchTail (ofBits (reserved ++ encodedCounts counts (legacyBytes ++ wideHeader))) (.atom "all") 8 = true :=
    match_aligned_suffix (encoding_tail_aligned reservedWidth legacyAligned)
  simp only [«time_block/1», match_magic_field, match_uint8_field, extract, tailMatch,
    version_guard, ite_eq_left wide, Lynx.Except.guard_ok, Term.true, header,
    Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok, decodedBlock]
  have block : «block_size/2» (countsTerm counts) (.integer 4) = .ok (.integer (countBytes counts 4)) :=
    block_size_counts_every_section counts 4
  change «header/1» (ofBits wideHeader) = _ at next
  rw [block, Lynx.Except.ok_bind, discard]
  simp only [match_aligned_suffix wideAligned, next, Lynx.Except.ok_bind, decodedBlock]

end Elixir.BeamJQ.TimeZoneLawsTest
