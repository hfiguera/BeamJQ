module

public import Elixir.BeamJQ.FormatEscapeLawsTest
public import Elixir.BeamJQ.Format

@[expose] public section

namespace Elixir.BeamJQ.FormatEscapeLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Format Erlang.erlang

def escapedBinary (bytes : List UInt8) : Term := .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

def escapeMap (entries : List (Nat × List UInt8)) : Term :=
  .map (entries.map fun (key, bytes) => (.integer key, escapedBinary bytes))

def substitute (entries : List (Nat × List UInt8)) (byte : UInt8) : List UInt8 :=
  if byte = 0 then [92, 48]
  else ((entries.find? fun entry => entry.1 == byte.toNat).map Prod.snd).getD [byte]

private theorem lookup_escape (entries : List (Nat × List UInt8)) (key : Nat) :
    Term.mapLookup (entries.map fun (index, bytes) => (.integer index, escapedBinary bytes)) (.integer key) =
      ((entries.find? fun entry => entry.1 == key).map fun entry => escapedBinary entry.2) := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    obtain ⟨index, bytes⟩ := entry
    by_cases same : index = key
    · subst index
      simp [Term.mapLookup, Term.equalExact_eq_decide]
    · have different : (key : Int) ≠ (index : Int) := fun eq => same (Int.ofNat_inj.mp eq).symm
      simp [Term.mapLookup, Term.equalExact_eq_decide, different, same] at ih ⊢
      exact ih

theorem escape_byte_matches_the_table (entries : List (Nat × List UInt8)) (byte : UInt8) :
    «escape_byte/2» (.integer byte.toNat) (escapeMap entries) =
      .ok (escapedBinary (substitute entries byte)) := by
  by_cases zero : byte = 0
  · subst byte
    rfl
  · have nonzero : (byte.toNat : Int) ≠ 0 := by
      intro h
      apply zero
      exact UInt8.toNat_inj.mp (Int.ofNat_inj.mp h)
    unfold «escape_byte/2» escapeMap substitute
    split
    · rename_i hit
      exact (nonzero (Term.integer.inj hit)).elim
    · simp only [Term.getMapKeys_single, lookup_escape, ite_eq_right zero]
      cases entries.find? (fun entry => entry.1 == byte.toNat) with
      | none => exact integerSegment_byte byte
      | some entry => rfl

private theorem next_byte (byte : UInt8) (bytes : List UInt8) :
    matchInteger (escapedBinary (byte :: bytes)) (.integer 8) 1 false false =
      some (.integer byte.toNat, escapedBinary bytes) := matchInteger_byte byte bytes _

private theorem binary_tail (bytes : List UInt8) :
    matchTail (escapedBinary bytes) (.atom "all") 8 = true := by
  simp [matchTail, escapedBinary, bitSize]
  split <;> simp

private theorem nonempty_binary (byte : UInt8) (bytes : List UInt8) :
    matchEnd (escapedBinary (byte :: bytes)) = false := by
  simp [matchEnd, escapedBinary, bitSize, ByteArray.size]

private theorem escape_scan (entries : List (Nat × List UInt8)) (bytes accumulator : List UInt8) :
    «escape/3» (escapedBinary bytes) (escapeMap entries) (escapedBinary accumulator) =
      .ok (escapedBinary (accumulator ++ bytes.flatMap (substitute entries))) := by
  induction bytes generalizing accumulator with
  | nil =>
    rw [«escape/3».eq_def]
    have ended : matchEnd (escapedBinary []) = true := by decide
    simp [ended]
  | cons byte rest ih =>
    rw [«escape/3».eq_def, nonempty_binary]
    simp only [next_byte, binary_tail, extract, escape_byte_matches_the_table, Lynx.Except.ok_bind]
    have segment (bytes : List UInt8) : binarySegment (escapedBinary bytes) (.atom "all") 8 =
        .ok (escapedBinary bytes) := binarySegment_aligned _
    have joined : append (escapedBinary accumulator) (escapedBinary (substitute entries byte)) =
        .ok (escapedBinary (accumulator ++ substitute entries byte)) := append_bytes _ _
    simp only [segment, Except.bind, joined]
    simpa [List.flatMap_cons, List.append_assoc] using ih (accumulator ++ substitute entries byte)

theorem escape_substitutes_each_input_byte_once (entries : List (Nat × List UInt8)) (bytes : List UInt8) :
    «escape/2» (escapedBinary bytes) (escapeMap entries) =
      .ok (escapedBinary (bytes.flatMap (substitute entries))) := by
  unfold «escape/2»
  change «escape/3» (escapedBinary bytes) (escapeMap entries) (escapedBinary []) = _
  simpa using escape_scan entries bytes []

def htmlEntries : List (Nat × List UInt8) :=
  [(34, [38, 113, 117, 111, 116, 59]), (38, [38, 97, 109, 112, 59]),
    (39, [38, 97, 112, 111, 115, 59]), (60, [38, 108, 116, 59]), (62, [38, 103, 116, 59])]

def tsvEntries : List (Nat × List UInt8) :=
  [(9, [92, 116]), (10, [92, 110]), (13, [92, 114]), (92, [92, 92])]

theorem html_escapes_metacharacters_and_nul (bytes : List UInt8) :
    «run/2» (escapedBinary [104, 116, 109, 108]) (escapedBinary bytes) =
      .ok (.tuple #[.atom "ok", escapedBinary (bytes.flatMap (substitute htmlEntries))]) := by
  unfold «run/2»
  change («escape/2» (escapedBinary bytes) (escapeMap htmlEntries) >>= _) = _
  rw [escape_substitutes_each_input_byte_once]
  rfl

theorem tsv_escapes_separators_and_nul (bytes : List UInt8) :
    «quote_field/2» (escapedBinary bytes) (escapedBinary [116, 115, 118]) =
      .ok (escapedBinary (bytes.flatMap (substitute tsvEntries))) := by
  exact escape_substitutes_each_input_byte_once tsvEntries bytes

set_option maxRecDepth 4096 in
theorem escape_examples (nul : Bool) : «html_and_tsv_escape_bytes_without_reescaping_replacements:ensures/1» (if nul then Term.true else Term.false) =
    .ok Term.true := by
  unfold «html_and_tsv_escape_bytes_without_reescaping_replacements:ensures/1»
  cases nul
  · change (do
      let html ← «run/2» (escapedBinary [104, 116, 109, 108])
        (escapedBinary [195, 169, 60, 38, 62, 34, 39, 38, 97, 109, 112, 59])
      let tsv ← «quote_field/2» (escapedBinary [240, 159, 152, 128, 9, 10, 13, 92, 120])
        (escapedBinary [116, 115, 118])
      «=:=/2» (.tuple #[html, tsv]) _) = _
    simp only [html_escapes_metacharacters_and_nul, tsv_escapes_separators_and_nul, Lynx.Except.ok_bind]
    rfl
  · change (do
      let html ← «run/2» (escapedBinary [104, 116, 109, 108])
        (escapedBinary [195, 169, 60, 38, 62, 34, 39, 38, 97, 109, 112, 59, 0])
      let tsv ← «quote_field/2» (escapedBinary [240, 159, 152, 128, 9, 10, 13, 92, 120, 0])
        (escapedBinary [116, 115, 118])
      «=:=/2» (.tuple #[html, tsv]) _) = _
    simp only [html_escapes_metacharacters_and_nul, tsv_escapes_separators_and_nul, Lynx.Except.ok_bind]
    rfl

end Elixir.BeamJQ.FormatEscapeLawsTest
