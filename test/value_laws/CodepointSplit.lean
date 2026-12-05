module

public import Explode
public import Elixir.String

@[expose] public section

namespace Elixir.BeamJQ.ValueLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Value

def encodedScalars (values : List Nat) : Except Lynx.Exception (List Term) :=
  values.mapM (fun (value : Nat) => utf8Segment (.integer value))

theorem codepoint_scan_splits_sequence {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) :
    Elixir.String.«do_codepoints/1» (ofBits bits) = Term.list <$> encodedScalars values := by
  induction encoding with
  | empty =>
    rw [Elixir.String.«do_codepoints/1»]
    simp [empty_binary, matchInteger_byte_nil, matchEnd_byte_nil, extract, encodedScalars]
    rfl
  | @cons value remaining character rest encoded aligned matched suffix ih =>
    rw [Elixir.String.«do_codepoints/1»]
    simp [matched, extract, matchTail_bits, encodedScalars, encoded, ih]
    cases encodedScalars remaining <;> rfl

def splitResult (characters : List Term) : Term :=
  .tuple #[.atom "ok", .tuple #[.atom "array", .list characters]]

theorem split_splits_unicode_scalars {values : List Nat} {bits : List Bool}
    (encoding : Utf8Sequence values bits) :
    «split/2» (ofBits bits) (ofBits []) = splitResult <$> encodedScalars values := by
  cases encoding with
  | empty => rw [empty_binary]; rfl
  | cons encoded aligned matched suffix =>
    have encoding := Utf8Sequence.cons encoded aligned matched suffix
    have scanned := codepoint_scan_splits_sequence encoding
    rw [utf8_sequence_binary encoding] at scanned matched ⊢
    rw [empty_binary]
    unfold «split/2»
    split
    · rename_i _ _ _ subject _
      rw [subject, ← empty_binary, empty_utf8] at matched
      cases matched
    · rename_i subject _
      rw [subject] at scanned
      simp only [Elixir.String.«codepoints/1», scanned]
      cases encodedScalars _ <;> rfl
    · rename_i excludesCodepoints
      exact (excludesCodepoints _ _ _ rfl rfl).elim

theorem split_preserves_each_unicode_scalar (values : List Nat)
    (valid : ∀ value ∈ values, scalar value) :
    ∃ bits characters, Utf8Sequence values bits ∧
      encodedScalars values = .ok characters ∧
      «split/2» (ofBits bits) (ofBits []) = .ok (splitResult characters) := by
  obtain ⟨bits, encoding⟩ := utf8_sequence_exists values valid
  have encodes {values bits} (sequence : Utf8Sequence values bits) :
      ∃ characters, encodedScalars values = .ok characters := by
    induction sequence with
    | empty => exact ⟨[], rfl⟩
    | @cons value remaining character rest encoded aligned matched suffix ih =>
      obtain ⟨characters, tail⟩ := ih
      refine ⟨ofBits character :: characters, ?_⟩
      simp only [encodedScalars, List.mapM_cons, encoded, Lynx.Except.ok_bind] at tail ⊢
      rw [tail]
      rfl
  obtain ⟨characters, success⟩ := encodes encoding
  refine ⟨bits, characters, encoding, success, ?_⟩
  rw [split_splits_unicode_scalars encoding, success]
  rfl

end Elixir.BeamJQ.ValueLawsTest
