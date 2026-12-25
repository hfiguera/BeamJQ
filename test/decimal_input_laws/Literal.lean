module

public import Examples

@[expose] public section

namespace Elixir.BeamJQ.DecimalInputLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Decimal Erlang.erlang

theorem literal_parser_matches (bytes : List UInt8) :
    «parse_literal/1» (decimalBinary bytes) = «parse/1» (decimalBinary bytes) := by
  rw [«parse_literal/1», sign_produces_unsigned_bytes, Lynx.Except.ok_bind]
  let unsigned := unsignedBytes bytes
  change (Lynx.Except.andAlso («/=/2» (decimalBinary unsigned) (decimalBinary []))
    («digit_tail/1» (decimalBinary unsigned) >>= fun tail => «==/2» tail (decimalBinary [])) >>= _) = _
  rw [digit_tail_drops_the_maximal_digit_prefix, Lynx.Except.ok_bind]
  by_cases empty : unsigned = []
  · rw [empty]; rfl
  have nonempty : «/=/2» (decimalBinary unsigned) (decimalBinary []) = .ok Term.true := by
    cases h : unsigned with
    | nil => exact (empty h).elim
    | cons => rfl
  rw [nonempty]
  cases suffix : unsigned.dropWhile asciiDigit with
  | cons first rest => rfl
  | nil =>
    obtain ⟨accepted, pieces⟩ := integer_literal_parts bytes empty suffix
    change («coefficient/1» (decimalBinary unsigned) >>= _) = _
    rw [normalize_coefficient_preserves_the_significant_digits, Lynx.Except.ok_bind]
    unfold «parse/1»
    change _ = («decimal_source?/1» (decimalBinary bytes) >>= _)
    rw [decimal_grammar_matches_the_byte_scanner, accepted, Lynx.Except.ok_bind]
    change _ = («parts/1» (decimalBinary bytes) >>= _)
    rw [pieces, Lynx.Except.ok_bind]
    rfl

theorem literal_parser_law (source : Term)
    (required : «literal_parser_matches_decimal_parser:requires/1» source = .ok Term.true) :
    «literal_parser_matches_decimal_parser:ensures/1» source = .ok Term.true := by
  unfold «literal_parser_matches_decimal_parser:requires/1» at required
  obtain ⟨bytes, rfl⟩ := binary_as_decimal_bytes source required
  unfold «literal_parser_matches_decimal_parser:ensures/1»
  rw [literal_parser_matches]
  rcases parser_follows_numeric_or_special_grammar bytes with ⟨_, _, parsed⟩ | ⟨_, parsed⟩ <;>
    rw [parsed, Lynx.Except.ok_bind, Lynx.Except.ok_bind, «=:=/2_self»]

end Elixir.BeamJQ.DecimalInputLawsTest
