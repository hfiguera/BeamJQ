module

public import Elixir.BeamJQ.URIFormatLawsTest
public import Elixir.BeamJQ.Format
public import Elixir.URI
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.URIFormatLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Erlang.erlang

def uriBinary (bytes : List UInt8) : Term := .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)
def truth (flag : Bool) : Term := if flag then Term.true else Term.false

def unreserved (byte : Int) : Bool :=
  decide ((48 ≤ byte ∧ byte ≤ 57) ∨ (97 ≤ byte ∧ byte ≤ 122) ∨
    (65 ≤ byte ∧ byte ≤ 90) ∨ byte ∈ ([126, 95, 45, 46] : List Int))

private theorem range_matches (value low high : Int) :
    Lynx.Except.andAlso («is_integer/1» (.integer value))
      (Lynx.Except.andAlso («>=/2» (.integer value) (.integer low))
        («=</2» (.integer value) (.integer high))) =
      .ok (truth (decide (low ≤ value ∧ value ≤ high))) := by
  by_cases a : low ≤ value <;> by_cases b : value ≤ high <;>
    simp [«is_integer/1», a, b, truth, Term.true, Term.false]

private theorem membership_matches (value : Int) (bytes : List Int) :
    Term.isMember (.integer value) (bytes.map Term.integer) =
      truth (decide (value ∈ bytes)) := by
  induction bytes with
  | nil => rfl
  | cons byte tail ih =>
    by_cases hit : value = byte
    · subst byte
      simp [truth]
    · simpa [Int.compare_eq_eq, hit, truth, Term.true, Term.false] using ih

private theorem otp_unreserved_matches_the_ascii_set (value : Int) :
    Elixir.URI.«char_unreserved?/1» (.integer value) = .ok (truth (unreserved value)) := by
  have punct : Term.isMember (.integer value) [.integer 126, .integer 95, .integer 45, .integer 46] =
      truth (decide (value ∈ ([126, 95, 45, 46] : List Int))) := membership_matches value [126, 95, 45, 46]
  simp only [Elixir.URI.«char_unreserved?/1», range_matches, punct, unreserved]
  by_cases digit : 48 ≤ value ∧ value ≤ 57 <;> by_cases lower : 97 ≤ value ∧ value ≤ 122 <;>
    by_cases upper : 65 ≤ value ∧ value ≤ 90 <;>
    simp [digit, lower, upper, truth, Term.true, Term.false]

def hexCode (nibble : Nat) : Nat := if nibble ≤ 9 then nibble + 48 else nibble + 55
def escapedOctet (byte : UInt8) : List UInt8 :=
  if unreserved byte.toNat then [byte]
  else [37, UInt8.ofNat (hexCode (byte.toNat / 16)), UInt8.ofNat (hexCode (byte.toNat % 16))]

theorem uri_length_counts_three_bytes_per_escape (bytes : List UInt8) :
    (bytes.flatMap escapedOctet).length =
      bytes.length + 2 * (bytes.filter fun byte => !(unreserved byte.toNat)).length := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    cases safe : unreserved byte.toNat <;> simp [escapedOctet, safe, ih] <;> omega

private theorem hexadecimal_digit (nibble : Nat) :
    Elixir.URI.«hex/1» (.integer nibble) = .ok (.integer (hexCode nibble)) := by
  have limit : (nibble : Int) ≤ (9 : Int) ↔ nibble ≤ 9 := Int.ofNat_le
  by_cases digit : nibble ≤ 9 <;>
    simp [Elixir.URI.«hex/1», hexCode, limit, digit, Term.true, Term.false] <;> omega

private theorem segment_byte (byte : UInt8) :
    integerSegment (.integer byte.toNat) (.integer 8) 1 false = .ok (uriBinary [byte]) :=
  integerSegment_byte byte

private theorem segment_hex (nibble : Nat) (bound : nibble < 16) :
    integerSegment (.integer (hexCode nibble)) (.integer 8) 1 false =
      .ok (uriBinary [UInt8.ofNat (hexCode nibble)]) := by
  have fits : hexCode nibble < UInt8.size := by
    unfold hexCode UInt8.size
    split <;> omega
  have same := UInt8.toNat_ofNat_of_lt' fits
  simpa only [same] using segment_byte (UInt8.ofNat (hexCode nibble))

private theorem concatenates (left right : List UInt8) :
    append (uriBinary left) (uriBinary right) = .ok (uriBinary (left ++ right)) :=
  append_bytes left right

def uriPredicate : Term := .function true "Elixir.URI" "char_unreserved?" 1 #[]

theorem otp_percent_encodes_one_octet (depth : Nat) (byte : UInt8) :
    Elixir.URI.«percent/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (.integer byte.toNat) uriPredicate = .ok (uriBinary (escapedOctet byte)) := by
  have invoked : Lynx.Dispatcher.pure (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      uriPredicate #[.integer byte.toNat] = .ok (truth (unreserved byte.toNat)) := by
    unfold uriPredicate
    rw [Erlang.program.«Elixir.URI:char_unreserved?/1».pure]
    exact otp_unreserved_matches_the_ascii_set byte.toNat
  have high : «bsr/2» (.integer byte.toNat) (.integer 4) =
      .ok (.integer (byte.toNat / 16 : Nat)) := by
    simp only [«bsr/2», ← Int.natCast_shiftRight, Nat.shiftRight_eq_div_pow]
  have low : «band/2» (.integer byte.toNat) (.integer 15) =
      .ok (.integer (byte.toNat % 16 : Nat)) := by
    have masked := «band/2_mask» (byte.toNat : Int) 4 (by omega)
    simpa [Int.natCast_emod] using masked
  have highLt : byte.toNat / 16 < 16 := by have := byte.toNat_lt; omega
  have lowLt : byte.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have percent : integerSegment (.integer 37) (.integer 8) 1 false = .ok (uriBinary [37]) :=
    segment_byte 37
  unfold Elixir.URI.«percent/2»
  rw [invoked, Lynx.Except.ok_bind]
  cases safe : unreserved byte.toNat
  · simp only [truth, safe, Term.false, Term.isMember_cons, Term.isMember_nil,
      Lynx.Except.guard_ok, escapedOctet]
    change («bsr/2» (.integer byte.toNat) (.integer 4) >>= _) = _
    simp only [high, low, hexadecimal_digit, Lynx.Except.ok_bind, percent, segment_hex _ highLt,
      segment_hex _ lowLt, Except.bind, concatenates, List.singleton_append]
    rfl
  · simp [truth, safe, segment_byte, escapedOctet]

private theorem uri_next_byte (byte : UInt8) (bytes : List UInt8) :
    matchInteger (uriBinary (byte :: bytes)) (.integer 8) 1 false false =
      some (.integer byte.toNat, uriBinary bytes) := matchInteger_byte byte bytes _

private theorem unit_one_tail (bytes : List UInt8) :
    matchTail (uriBinary bytes) (.atom "all") 1 = true := by simp [uriBinary, matchTail, Nat.mod_one]

private theorem unit_one_segment (bytes : List UInt8) :
    binarySegment (uriBinary bytes) (.atom "all") 1 = .ok (uriBinary bytes) := by
  have aligned : ofBits (toBits ⟨bytes.toArray⟩ 0) = uriBinary bytes := ofBits_toBits_aligned _
  rw [← aligned]
  exact binarySegment_bits _

theorem uri_scans_bytes_left_to_right (depth : Nat) (bytes result : List UInt8) :
    Elixir.URI.«-encode/2-lbc$^0/2-/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (uriBinary bytes) (uriBinary result) uriPredicate =
      .ok (uriBinary (result ++ bytes.flatMap escapedOctet)) := by
  induction bytes generalizing result with
  | nil =>
    rw [Elixir.URI.«-encode/2-lbc$^0/2-/3».eq_def]
    have missing : matchInteger (uriBinary []) (.integer 8) 1 false false = none := rfl
    simp [missing, extract, unit_one_tail]
  | cons byte rest ih =>
    rw [Elixir.URI.«-encode/2-lbc$^0/2-/3».eq_def]
    simp only [uri_next_byte, unit_one_tail, extract, otp_percent_encodes_one_octet, Lynx.Except.ok_bind,
      unit_one_segment, Except.bind, concatenates]
    simpa [List.flatMap_cons, List.append_assoc] using ih (result ++ escapedOctet byte)

theorem uri_format_matches_percent_encoding (depth : Nat) (bytes : List UInt8) :
    Elixir.BeamJQ.Format.«run/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (uriBinary [117, 114, 105]) (uriBinary bytes) =
      .ok (.tuple #[.atom "ok", uriBinary (bytes.flatMap escapedOctet)]) := by
  unfold Elixir.BeamJQ.Format.«run/2» Elixir.URI.«encode/2»
  change (Elixir.URI.«-encode/2-lbc$^0/2-/3» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
    (uriBinary bytes) (uriBinary []) uriPredicate >>= _) = _
  rw [uri_scans_bytes_left_to_right, Lynx.Except.ok_bind]
  rfl

set_option maxRecDepth 4096 in
theorem uri_example : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
    Lynx.apply «uri_encoding_preserves_unreserved_bytes_and_encodes_utf8_bytewise:ensures/0»
      Erlang.program.fun_table depth = .ok Term.true := by
  refine ⟨0, ?_⟩
  intro depth _
  unfold Lynx.apply «uri_encoding_preserves_unreserved_bytes_and_encodes_utf8_bytewise:ensures/0»
  change (Elixir.BeamJQ.Format.«run/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
    (uriBinary [117, 114, 105]) (uriBinary [97, 90, 48, 126, 45, 95, 46, 32, 43, 47, 195, 169, 0]) >>= _) = _
  rw [uri_format_matches_percent_encoding, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

end Elixir.BeamJQ.URIFormatLawsTest
