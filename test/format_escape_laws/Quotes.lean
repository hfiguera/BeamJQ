module

public import ByteEscapes

@[expose] public section

namespace Elixir.BeamJQ.FormatEscapeLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Format Erlang.erlang

def csvEntries : List (Nat × List UInt8) := [(34, [34, 34])]
def shellEntries : List (Nat × List UInt8) := [(39, [39, 92, 39, 39])]

theorem wraps_substitution_in_the_delimiter (delimiter : UInt8)
    (entries : List (Nat × List UInt8)) (bytes : List UInt8) :
    «quote/3» (escapedBinary bytes) (.integer delimiter.toNat) (escapeMap entries) =
      .ok (escapedBinary (delimiter :: bytes.flatMap (substitute entries) ++ [delimiter])) := by
  unfold «quote/3»
  rw [escape_substitutes_each_input_byte_once, Lynx.Except.ok_bind]
  have byte : integerSegment (.integer delimiter.toNat) (.integer 8) 1 false =
      .ok (escapedBinary [delimiter]) := integerSegment_byte delimiter
  have segment (bytes : List UInt8) : binarySegment (escapedBinary bytes) (.atom "all") 8 =
      .ok (escapedBinary bytes) := binarySegment_aligned _
  have joined (left right : List UInt8) : append (escapedBinary left) (escapedBinary right) =
      .ok (escapedBinary (left ++ right)) := append_bytes left right
  simp only [byte, segment, Except.bind, joined, List.singleton_append]
  rfl

theorem csv_doubles_inner_quotes (bytes : List UInt8) :
    «quote_field/2» (escapedBinary bytes) (escapedBinary [99, 115, 118]) =
      .ok (escapedBinary (34 :: bytes.flatMap (substitute csvEntries) ++ [34])) :=
  wraps_substitution_in_the_delimiter 34 csvEntries bytes

theorem shell_quotes_single_quote_bytes (bytes : List UInt8) :
    «quote_field/2» (escapedBinary bytes) (escapedBinary [115, 104]) =
      .ok (escapedBinary (39 :: bytes.flatMap (substitute shellEntries) ++ [39])) :=
  wraps_substitution_in_the_delimiter 39 shellEntries bytes

theorem quote_examples (nul : Bool) : «csv_and_shell_quote_strings_and_escape_nul:ensures/1» (if nul then Term.true else Term.false) = .ok Term.true := by
  unfold «csv_and_shell_quote_strings_and_escape_nul:ensures/1»
  cases nul
  · change (do
      let csv ← «quote_field/2» (escapedBinary [195, 169, 34, 39]) (escapedBinary [99, 115, 118])
      let shell ← «quote_field/2» (escapedBinary [195, 169, 34, 39]) (escapedBinary [115, 104])
      «=:=/2» (.tuple #[csv, shell]) _) = _
    simp only [csv_doubles_inner_quotes, shell_quotes_single_quote_bytes, Lynx.Except.ok_bind]
    rfl
  · change (do
      let csv ← «quote_field/2» (escapedBinary [195, 169, 0, 34, 39]) (escapedBinary [99, 115, 118])
      let shell ← «quote_field/2» (escapedBinary [195, 169, 0, 34, 39]) (escapedBinary [115, 104])
      «=:=/2» (.tuple #[csv, shell]) _) = _
    simp only [csv_doubles_inner_quotes, shell_quotes_single_quote_bytes, Lynx.Except.ok_bind]
    rfl

end Elixir.BeamJQ.FormatEscapeLawsTest
