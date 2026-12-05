module

public import Explode

@[expose] public section

namespace Elixir.BeamJQ.ValueLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Value
open Erlang.erlang

def isolatedWhitespace : List Nat :=
  [32, 133, 160, 5760, 8232, 8233, 8239, 8287, 12288]

def jqWhitespace (value : Nat) : Bool :=
  decide ((9 ≤ value ∧ value ≤ 13) ∨ (8192 ≤ value ∧ value ≤ 8202) ∨ value ∈ isolatedWhitespace)

private theorem integer_membership (value : Nat) (candidates : List Nat) :
    Term.isMember (.integer value) (candidates.map fun n => .integer (Int.ofNat n)) =
      (if value ∈ candidates then Term.true else Term.false) := by
  induction candidates with
  | nil => rfl
  | cons candidate rest ih =>
    by_cases hit : value = candidate
    · subst candidate
      simp [Term.true]
    · simpa [Int.compare_eq_eq, Int.ofNat_inj, hit, Term.true, Term.false] using ih

theorem whitespace_matches_jq (value : Nat) :
    «whitespace?/1» (.integer value) = .ok (if jqWhitespace value then Term.true else Term.false) := by
  have candidates : isolatedWhitespace.map (fun n => Term.integer (Int.ofNat n)) =
      [Term.integer 32, .integer 133, .integer 160, .integer 5760, .integer 8232,
        .integer 8233, .integer 8239, .integer 8287, .integer 12288] := rfl
  rw [«whitespace?/1», ← candidates, integer_membership]
  have lowerAscii : (9 : Int) ≤ (value : Int) ↔ 9 ≤ value := Int.ofNat_le
  have upperAscii : (value : Int) ≤ (13 : Int) ↔ value ≤ 13 := Int.ofNat_le
  have lowerUnicode : (8192 : Int) ≤ (value : Int) ↔ 8192 ≤ value := Int.ofNat_le
  have upperUnicode : (value : Int) ≤ (8202 : Int) ↔ value ≤ 8202 := Int.ofNat_le
  simp only [«is_integer/1», «>=/2_integers», «=</2_integers»,
    lowerAscii, upperAscii, lowerUnicode, upperUnicode]
  by_cases lo : 9 ≤ value <;> by_cases hi : value ≤ 13 <;>
    by_cases lo' : 8192 ≤ value <;> by_cases hi' : value ≤ 8202 <;>
    simp [jqWhitespace, lo, hi, lo', hi', Term.true, Term.false]

theorem match_binary_tail {values : List Nat} {bits : List Bool} (encoding : Utf8Sequence values bits) :
    matchTail (ofBits bits) (.atom "all") 8 = true := by
  change (bitSize (pack bits) _ % 8 == 0) = true
  rw [pack_bitSize, utf8_sequence_aligned encoding]
  rfl

private theorem leading_trim_sequence {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) :
    ∃ trimmed, «trim_left/1» (ofBits bits) = .ok (ofBits trimmed) ∧
      Utf8Sequence (values.dropWhile jqWhitespace) trimmed := by
  induction encoding with
  | empty =>
    exact ⟨[], by rw [«trim_left/1».eq_def]; simp [empty_utf8, extract], .empty⟩
  | @cons value values character rest encoded aligned matched suffix ih =>
    obtain ⟨trimmed, scan, remains⟩ := ih
    have step := whitespace_matches_jq value
    cases white : jqWhitespace value
    · refine ⟨character ++ rest, ?_, ?_⟩
      · rw [«trim_left/1».eq_def]
        simp [matched, extract, match_binary_tail suffix, step, white, Term.false]
      · simpa [List.dropWhile_cons, white] using Utf8Sequence.cons encoded aligned matched suffix
    · refine ⟨trimmed, ?_, ?_⟩
      · rw [«trim_left/1».eq_def]
        simp [matched, extract, match_binary_tail suffix, step, white, Term.true, scan]
      · simpa [List.dropWhile_cons, white] using remains

def trimResult (value : Term) : Term := .tuple #[.atom "ok", value]

theorem ltrim_drops_leading_whitespace {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) :
    ∃ trimmed, «trim/2» (.atom "left") (ofBits bits) = .ok (trimResult (ofBits trimmed)) ∧
      Utf8Sequence (values.dropWhile jqWhitespace) trimmed := by
  obtain ⟨trimmed, scan, remains⟩ := leading_trim_sequence encoding
  refine ⟨trimmed, ?_, remains⟩
  rw [utf8_sequence_binary encoding]
  unfold «trim/2»
  change («trim_left/1» (.bitstring (pack bits) 0 (valid_aligned _)) >>= _) = _
  rw [← utf8_sequence_binary encoding, scan]
  rfl

theorem leading_trim_law : «ltrim_preserves_the_empty_binary:ensures/0» = .ok Term.true := by
  obtain ⟨_, trimmed, remains⟩ := ltrim_drops_leading_whitespace Utf8Sequence.empty
  cases remains
  rw [empty_binary] at trimmed
  unfold «ltrim_preserves_the_empty_binary:ensures/0»
  rw [trimmed, Lynx.Except.ok_bind]
  simp [trimResult, «=:=/2»]

end Elixir.BeamJQ.ValueLawsTest
