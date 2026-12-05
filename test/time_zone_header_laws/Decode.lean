module

public import Block
public import Period
public import Transition
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.TimeZoneLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.TimeZone

theorem period_from_raw_data_selects_the_record
    (dispatch : Lynx.Dispatcher) (data : Term) (counts : HeaderCounts) (width : Nat)
    (timestamp : Term) (record : Int) {times indices records names unused : List Bool}
    (block : «time_block/1» dispatch data =
      .ok (.tuple #[.atom "ok", decodedBlock counts (times ++ (indices ++ (records ++ (names ++ unused)))),
        .integer width]))
    (timeWidth : times.length = counts.transitions.toNat * width * 8)
    (indexWidth : indices.length = counts.transitions.toNat * 8)
    (recordWidth : records.length = counts.types.toNat * 6 * 8)
    (nameWidth : names.length = counts.abbreviations.toNat * 8)
    (aligned : unused.length % 8 = 0)
    (selected : «find_index/5» (ofBits times) (ofBits indices) (.integer (width * 8 : Nat)) timestamp
      (.integer 0) = .ok (.integer record)) :
    «period_from_data/2» dispatch data timestamp =
      «period_record/3» (ofBits records) (ofBits names) (.integer (record * 6)) := by
  simp only [«period_from_data/2», Lynx.Except.pure_eq_ok, block, Lynx.Except.ok_bind]
  exact read_period_splits_the_data_sections counts width timestamp record
    timeWidth indexWidth recordWidth nameWidth aligned selected

theorem period_from_raw_data_follows_the_transition_table
    (dispatch : Lynx.Dispatcher) (data : Term) (counts : HeaderCounts) (width : Nat) (timestamp : Int)
    {times indices records names unused : List Bool} {entries : List (Int × Int)}
    (block : «time_block/1» dispatch data =
      .ok (.tuple #[.atom "ok", decodedBlock counts (times ++ (indices ++ (records ++ (names ++ unused)))),
        .integer width]))
    (timeWidth : times.length = counts.transitions.toNat * width * 8)
    (indexWidth : indices.length = counts.transitions.toNat * 8)
    (recordWidth : records.length = counts.types.toNat * 6 * 8)
    (nameWidth : names.length = counts.abbreviations.toNat * 8)
    (aligned : unused.length % 8 = 0)
    (table : DecodedTransitions (.integer (width * 8 : Nat)) entries (ofBits times) (ofBits indices)) :
    «period_from_data/2» dispatch data (.integer timestamp) =
      «period_record/3» (ofBits records) (ofBits names) (.integer (selectIndex timestamp 0 entries * 6)) :=
  period_from_raw_data_selects_the_record dispatch data counts width (.integer timestamp) _
    block timeWidth indexWidth recordWidth nameWidth aligned (transition_scan_follows_decoded_entries _ _ _ table)

theorem transitionless_tzif_reads_the_first_record
    (dispatch : Lynx.Dispatcher) (timestamp : Term) (version : UInt8) (counts : HeaderCounts)
    {reserved records names unused : List Bool}
    (reservedWidth : reserved.length = 120) (legacy : ¬ usesWideBlock version)
    (transitionless : counts.transitions.toNat = 0)
    (recordWidth : records.length = counts.types.toNat * 6 * 8)
    (nameWidth : names.length = counts.abbreviations.toNat * 8)
    (aligned : unused.length % 8 = 0) :
    «period_from_data/2» dispatch
      (ofBits (headerPayload version reserved counts (records ++ (names ++ unused)))) timestamp =
      «period_record/3» (ofBits records) (ofBits names) (.integer 0) := by
  have alignedData : (records ++ (names ++ unused)).length % 8 = 0 := by
    simp [List.length_append, Nat.add_mod, recordWidth, nameWidth, aligned]
  have block := time_block_uses_legacy_payload dispatch version counts reservedWidth alignedData legacy
  have found : «find_index/5» (ofBits []) (ofBits []) (.integer (4 * 8 : Nat)) timestamp (.integer 0) =
      .ok (.integer 0) := by
    rw [«find_index/5».eq_def]
    rfl
  exact period_from_raw_data_selects_the_record dispatch _ counts 4 timestamp 0
    (times := []) (indices := []) block
    (by simp [transitionless]) (by simp [transitionless]) recordWidth nameWidth aligned found

theorem empty_tzif_period_law (timestamp : Term) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «empty_tzif_data_returns_utc:ensures/1» Erlang.program.fun_table depth timestamp =
        .ok Term.true := by
  refine ⟨1, ?_⟩
  intro depth enough
  cases depth
  · omega
  · rfl

end Elixir.BeamJQ.TimeZoneLawsTest
