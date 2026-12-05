module

public import Elixir.BeamJQ.TimeZoneLawsTest
public import Elixir.BeamJQ.TimeZone

@[expose] public section

namespace Elixir.BeamJQ.TimeZoneLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.TimeZone
open Erlang.erlang

def zoneBytes (bytes : List UInt8) : Term :=
  .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

def selectIndex (timestamp : Int) (current : Int) : List (Int × Int) → Int
  | [] => current
  | (transition, index) :: rest =>
    if timestamp < transition then current else selectIndex timestamp index rest

inductive DecodedTransitions (width : Term) : List (Int × Int) → Term → Term → Prop
  | empty : DecodedTransitions width [] (zoneBytes []) (zoneBytes [])
  | cons {transition index : Int} {entries : List (Int × Int)} {nextTime nextIndex indices : Term}
      {first : UInt8} {remaining : List UInt8}
      (time : matchInteger (zoneBytes (first :: remaining)) width 1 true false =
        some (.integer transition, nextTime))
      (choice : matchInteger indices (.integer 8) 1 false false = some (.integer index, nextIndex))
      (timeTail : matchTail nextTime (.atom "all") 8 = true)
      (indexTail : matchTail nextIndex (.atom "all") 8 = true)
      (rest : DecodedTransitions width entries nextTime nextIndex) :
      DecodedTransitions width ((transition, index) :: entries) (zoneBytes (first :: remaining)) indices

theorem transition_scan_follows_decoded_entries (width : Term) (timestamp previous : Int)
    {entries : List (Int × Int)} {times indices : Term}
    (table : DecodedTransitions width entries times indices) :
    «find_index/5» times indices width (.integer timestamp) (.integer previous) =
      .ok (.integer (selectIndex timestamp previous entries)) := by
  induction table generalizing previous with
  | empty =>
    rw [«find_index/5».eq_def]
    rfl
  | @cons transition index entries nextTime nextIndex indices first remaining time choice timeTail indexTail rest ih =>
    unfold zoneBytes at time
    rw [zoneBytes, «find_index/5».eq_def]
    by_cases before : timestamp < transition <;>
      simp [time, choice, timeTail, indexTail, extract, «>/2_integers», selectIndex,
        before, Term.true, Term.false, ih]

theorem transition_law (timestamp : Term)
    (required : «offset_switches_at_the_transition:requires/1» timestamp = .ok Term.true) :
    «offset_switches_at_the_transition:ensures/1» timestamp = .ok Term.true := by
  cases timestamp <;> simp [«offset_switches_at_the_transition:requires/1», «is_integer/1»,
    Term.true, Term.false] at required
  rename_i timestamp
  have table : DecodedTransitions (.integer 32) [(1710054000, 1)]
      (zoneBytes [101, 237, 90, 112]) (zoneBytes [1]) :=
    .cons (by rfl) (by rfl) (by rfl) (by rfl) .empty
  have verified := transition_scan_follows_decoded_entries (.integer 32) timestamp 0 table
  unfold «offset_switches_at_the_transition:ensures/1»
  rw [«</2_integers»]
  by_cases before : timestamp < 1710054000 <;>
    simp only [before, ite_true, ite_false, Term.true, Term.false, Lynx.Except.pure_eq_ok,
      Lynx.Except.ok_bind] <;>
    change («find_index/5» (zoneBytes [101, 237, 90, 112]) (zoneBytes [1]) (.integer 32)
      (.integer timestamp) (.integer 0) >>= _) = _ <;>
    rw [verified, Lynx.Except.ok_bind] <;> simp [selectIndex, before, «=:=/2»]

end Elixir.BeamJQ.TimeZoneLawsTest
