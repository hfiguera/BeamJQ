module

import all Lynx.Term.Bitstring.Matching
public import Percent
public import Lynx.Modules.Erlang.binary

@[expose] public section

namespace Elixir.BeamJQ.URIFormatLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Format Erlang.erlang

def hexDigit (byte : UInt8) : Bool :=
  let i : Int := byte.toNat
  decide ((48 ≤ i ∧ i ≤ 57) ∨ (65 ≤ i ∧ i ≤ 70) ∨ (97 ≤ i ∧ i ≤ 102))

private theorem hex_uses_ascii (byte : UInt8) :
    «hexadecimal?/1» (.integer byte.toNat) = .ok (truth (hexDigit byte)) := by
  simp only [«hexadecimal?/1», range_matches, hexDigit]
  by_cases digit : (48 : Int) ≤ byte.toNat ∧ (byte.toNat : Int) ≤ 57 <;>
    by_cases upper : (65 : Int) ≤ byte.toNat ∧ (byte.toNat : Int) ≤ 70 <;>
    by_cases lower : (97 : Int) ≤ byte.toNat ∧ (byte.toNat : Int) ≤ 102 <;>
    simp [digit, upper, lower, truth, Term.true, Term.false]

private theorem no_percent_is_valid (bytes : List UInt8) (absent : 37 ∉ bytes) :
    «valid_uri_escapes?/1» (uriBinary bytes) = .ok Term.true := by
  have matchAbsent : Erlang.binary.«match/2» (uriBinary bytes) (uriBinary [37]) = .ok (.atom "nomatch") :=
    Erlang.binary.match_absent 37 bytes absent
  rw [«valid_uri_escapes?/1».eq_def]
  change (Erlang.binary.«match/2» (uriBinary bytes) (uriBinary [37]) >>= _) = _
  rw [matchAbsent]
  rfl

private theorem exact_prefix (before after : List UInt8) :
    matchBinary (uriBinary (before ++ after)) (.integer before.length) 8 =
      some (uriBinary before, uriBinary after) := by
  let head := toBits ⟨before.toArray⟩ 0
  let tail := toBits ⟨after.toArray⟩ 0
  have joined : toBits ⟨(before ++ after).toArray⟩ 0 = head ++ tail := by
    simp only [head, tail, toBits_append, toBits_bytes before]
  have size : head.length = before.length * 8 := by
    simp [head, toBits_length_aligned, ByteArray.size]
  have beforeTerm : ofBits head = uriBinary before := ofBits_toBits_aligned _
  have afterTerm : ofBits tail = uriBinary after := ofBits_toBits_aligned _
  simp only [matchBinary_eq_bitwise, uriBinary, joined, Int.natCast_nonneg, Int.toNat_natCast, Nat.reduceLeDiff,
    true_and, ← size, List.length_append, Nat.le_add_right, ↓reduceIte, List.take_left, List.drop_left]
  exact congrArg some (Prod.ext beforeTerm afterTerm)

theorem full_byte_tail (bytes : List UInt8) : matchTail (uriBinary bytes) (.atom "all") 8 = true := by
  simp [matchTail, uriBinary, bitSize]
  split <;> simp

theorem empty_has_no_byte :
    matchInteger (uriBinary []) (.integer 8) 1 false false = none := rfl

private theorem inspect_first_percent (before after : List UInt8) (absent : 37 ∉ before) :
    Erlang.binary.«match/2» (uriBinary (before ++ 37 :: after)) (uriBinary [37]) =
      .ok (.tuple #[.integer before.length, .integer 1]) :=
  Erlang.binary.match_first 37 before after absent

private theorem following_percent_requires_a_pair (before after : List UInt8) (absent : 37 ∉ before) :
    «valid_uri_escapes?/1» (uriBinary (before ++ 37 :: after)) =
      match after with
      | high :: low :: rest =>
        if hexDigit high && hexDigit low then «valid_uri_escapes?/1» (uriBinary rest) else .ok Term.false
      | _ => .ok Term.false := by
  rw [«valid_uri_escapes?/1».eq_def]
  change (Erlang.binary.«match/2» (uriBinary (before ++ 37 :: after)) (uriBinary [37]) >>= _) = _
  rw [inspect_first_percent before after absent, Lynx.Except.ok_bind]
  simp only [exact_prefix, uri_next_byte, extract]
  cases after with
  | nil => simp [empty_has_no_byte]
  | cons high after =>
    cases after with
    | nil => simp [uri_next_byte, empty_has_no_byte]
    | cons low rest =>
      simp only [uri_next_byte, full_byte_tail, hex_uses_ascii]
      cases h : hexDigit high <;> cases l : hexDigit low <;>
        simp_all [truth, Term.true, Term.false]

def uriEscapeSyntax : List UInt8 → Bool
  | [] => true
  | 37 :: high :: low :: rest => hexDigit high && hexDigit low && uriEscapeSyntax rest
  | 37 :: _ => false
  | _ :: rest => uriEscapeSyntax rest

theorem plain_prefix_does_not_affect_syntax (before after : List UInt8) (absent : 37 ∉ before) :
    uriEscapeSyntax (before ++ after) = uriEscapeSyntax after := by
  induction before with
  | nil => rfl
  | cons byte rest ih =>
    simp only [List.mem_cons, not_or] at absent
    have notPercent := Ne.symm absent.1
    cases rest ++ after with
    | nil => simpa [uriEscapeSyntax, notPercent] using ih absent.2
    | cons first tail =>
      cases tail <;> simpa [uriEscapeSyntax, notPercent] using ih absent.2

private theorem take_nonpercent_has_no_percent (source : List UInt8) :
    37 ∉ source.takeWhile (· != 37) := by
  induction source with
  | nil => simp
  | cons byte rest ih =>
    by_cases h : byte = 37
    · simp [h]
    · simp [h, Ne.symm h, ih]

private theorem remaining_source_starts_at_percent (source : List UInt8) :
    source.dropWhile (· != 37) = [] ∨ ∃ rest, source.dropWhile (· != 37) = 37 :: rest := by
  induction source with
  | nil => exact Or.inl rfl
  | cons byte rest ih =>
    by_cases h : byte = 37
    · subst byte
      exact Or.inr ⟨rest, rfl⟩
    · simpa [h] using ih

theorem uri_validation_checks_every_percent_escape (source : List UInt8) :
    «valid_uri_escapes?/1» (uriBinary source) = .ok (truth (uriEscapeSyntax source)) := by
  let before := source.takeWhile (· != 37)
  have absent : 37 ∉ before := take_nonpercent_has_no_percent source
  have partition : before ++ source.dropWhile (· != 37) = source := List.takeWhile_append_dropWhile
  rcases remaining_source_starts_at_percent source with ended | ⟨after, tail⟩
  · rw [ended, List.append_nil] at partition
    rw [← partition, no_percent_is_valid before absent]
    have recognizes : uriEscapeSyntax before = true := by
      simpa [uriEscapeSyntax] using plain_prefix_does_not_affect_syntax before [] absent
    rw [recognizes]
    rfl
  · rw [tail] at partition
    rw [← partition, following_percent_requires_a_pair before after absent,
      plain_prefix_does_not_affect_syntax before (37 :: after) absent]
    cases after with
    | nil => rfl
    | cons high after =>
      cases after with
      | nil => rfl
      | cons low rest =>
        have shorter : rest.length < source.length := by
          rw [← partition]
          simp only [List.length_append, List.length_cons]
          omega
        have checked := uri_validation_checks_every_percent_escape rest
        cases h : hexDigit high <;> cases l : hexDigit low <;>
          simp [uriEscapeSyntax, h, l, truth, checked]
termination_by source.length

set_option maxRecDepth 4096 in
theorem uri_validation_examples (suffix : Term)
    (typed : «uri_validation_requires_two_ascii_hexadecimal_digits_after_every_percent:requires/1» suffix = .ok Term.true) :
    «uri_validation_requires_two_ascii_hexadecimal_digits_after_every_percent:ensures/1» suffix = .ok Term.true := by
  unfold «uri_validation_requires_two_ascii_hexadecimal_digits_after_every_percent:requires/1» at typed
  cases suffix <;> simp [«is_binary/1», Lynx.Term.true, Lynx.Term.false] at typed
  rename_i bytes bits valid
  by_cases aligned : bits = 0
  case neg => simp [aligned] at typed
  subst bits
  obtain ⟨data⟩ := bytes
  have mark : integerSegment (.integer 623194672) (.integer 32) 1 false = .ok (uriBinary [37,37,50,48]) := rfl
  have joined := append_bytes [37,37,50,48] data.toList
  simp [uriBinary] at joined mark
  simp only [«uri_validation_requires_two_ascii_hexadecimal_digits_after_every_percent:ensures/1», mark, binarySegment_aligned, Except.bind, joined, Lynx.Except.ok_bind]
  change (do
    let a ← «valid_uri_escapes?/1» (uriBinary [195, 169, 37, 50, 48, 37, 50, 102, 37, 70, 70])
    let b ← «valid_uri_escapes?/1» (uriBinary [110, 111, 116, 104, 105, 110, 103, 32, 116, 111, 32, 101, 115, 99, 97, 112, 101])
    let c ← «valid_uri_escapes?/1» (uriBinary [97, 37, 50, 48, 98, 37])
    let d ← «valid_uri_escapes?/1» (uriBinary [37, 48])
    let e ← «valid_uri_escapes?/1» (uriBinary [37, 239, 188, 167, 102])
    let f ← «valid_uri_escapes?/1» (uriBinary (37 :: 37 :: 50 :: 48 :: data.toList))
    «=:=/2» (.tuple #[a, b, c, d, e, f]) _) = _
  simp only [uri_validation_checks_every_percent_escape, Lynx.Except.ok_bind]
  rfl

end Elixir.BeamJQ.URIFormatLawsTest
