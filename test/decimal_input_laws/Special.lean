module

public import Syntax

@[expose] public section

namespace Elixir.BeamJQ.DecimalInputLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Decimal
open Erlang.erlang

def asciiPrefix : List UInt8 → List UInt8 → Option (List UInt8)
  | source, [] => some source
  | [], _ :: _ => none
  | byte :: rest, lower :: suffix =>
    if byte.toNat = lower.toNat ∨ byte.toNat + 32 = lower.toNat
    then asciiPrefix rest suffix else none

theorem ascii_prefix_consumes_matching_bytes (source pattern : List UInt8) :
    «ascii_prefix/2» (decimalBinary source) (decimalBinary pattern) =
      .ok (binaryOrError (asciiPrefix source pattern)) := by
  induction pattern generalizing source with
  | nil =>
    have ended : matchEnd (decimalBinary []) = true := by decide
    rw [«ascii_prefix/2».eq_def, ended]
    simp [asciiPrefix, binaryOrError]
  | cons lower suffix ih =>
    rw [«ascii_prefix/2».eq_def, decimal_not_end]
    cases source with
    | nil => rfl
    | cons byte rest =>
      simp only [decimal_first_byte, decimal_binary_tail, extract, «+/2_integers»,
        Lynx.Except.ok_bind, asciiPrefix]
      have lowerEq : (byte.toNat : Int) = (lower.toNat : Int) ↔ byte.toNat = lower.toNat :=
        Int.ofNat_inj
      have upperEq : (byte.toNat : Int) + 32 = (lower.toNat : Int) ↔ byte.toNat + 32 = lower.toNat := by omega
      by_cases direct : byte.toNat = lower.toNat <;> by_cases upper : byte.toNat + 32 = lower.toNat <;>
        simp [«==/2», lowerEq, upperEq, direct, upper, ih,
          binaryOrError, Term.true, Term.false]

def signalSuffix : List UInt8 → List UInt8
  | 115 :: rest | 83 :: rest => rest
  | bytes => bytes

def nanResult (bytes : List UInt8) : Term :=
  if (asciiPrefix (signalSuffix bytes) [110, 97, 110]).any (fun payload => payload.all (· == 48))
  then .tuple #[.atom "ok", .tuple #[.atom "number", .atom "nan"]]
  else .atom "error"

private theorem zeros_only_iff_empty_tail (bytes : List UInt8) :
    bytes.dropWhile (· == 48) = [] ↔ bytes.all (· == 48) = true := by
  induction bytes with
  | nil => simp
  | cons byte rest ih =>
    by_cases zero : byte = 48 <;> simp [zero, ih]

private theorem nan_payload_requires_only_zeros (bytes : List UInt8) :
    «nan_payload/1» (decimalBinary bytes) =
      .ok (if (asciiPrefix bytes [110, 97, 110]).any (fun payload => payload.all (· == 48))
        then .tuple #[.atom "ok", .tuple #[.atom "number", .atom "nan"]] else .atom "error") := by
  unfold «nan_payload/1»
  have scanned : «ascii_prefix/2» (decimalBinary bytes) (decimalBinary [110, 97, 110]) =
      .ok (binaryOrError (asciiPrefix bytes [110, 97, 110])) :=
    ascii_prefix_consumes_matching_bytes bytes _
  change («ascii_prefix/2» (decimalBinary bytes) (decimalBinary [110, 97, 110]) >>= _) = _
  rw [scanned, Lynx.Except.ok_bind]
  cases recognized : asciiPrefix bytes [110, 97, 110] with
  | none => rfl
  | some payload =>
    change («drop_leading_zeros/1» (decimalBinary payload) >>= _) =
      .ok (if payload.all (· == 48) then _ else _)
    rw [strip_leading_zeros_preserves_the_remaining_bytes, Lynx.Except.ok_bind]
    have empty := zeros_only_iff_empty_tail payload
    cases normalized : payload.dropWhile (· == 48) <;> simp_all [decimalBinary] <;> assumption

theorem nan_recognizes_optional_signal_and_zero_payload (bytes : List UInt8) :
    «parse_nan/1» (decimalBinary bytes) = .ok (nanResult bytes) := by
  cases bytes with
  | nil => exact nan_payload_requires_only_zeros []
  | cons byte rest =>
    have s : (byte.toNat : Int) = 115 ↔ byte = 115 := by
      change (byte.toNat : Int) = ((115 : UInt8).toNat : Int) ↔ _
      exact Int.ofNat_inj.trans UInt8.toNat_inj
    have S : (byte.toNat : Int) = 83 ↔ byte = 83 := by
      change (byte.toNat : Int) = ((83 : UInt8).toNat : Int) ↔ _
      exact Int.ofNat_inj.trans UInt8.toNat_inj
    by_cases lower : byte = 115 <;> by_cases upper : byte = 83 <;>
      simp [«parse_nan/1», decimal_first_byte, decimal_binary_tail, extract, s, S, lower, upper,
        signalSuffix, nanResult, nan_payload_requires_only_zeros]

def infinityResult (negative : Bool) : Term :=
  .tuple #[.atom "ok", .tuple #[.atom "decimal", .atom "infinity", .integer 0,
    if negative then Term.true else Term.false,
    .atom (if negative then "negative_infinity" else "positive_infinity")]]

def specialSyntax (bytes : List UInt8) : Term :=
  let unsigned := unsignedBytes bytes
  match asciiPrefix unsigned [105, 110, 102] with
  | none => nanResult unsigned
  | some suffix =>
    if suffix = [] ∨ asciiPrefix suffix [105, 110, 105, 116, 121] = some []
    then infinityResult (negativeSign bytes)
    else .atom "error"

theorem special_parser_recognizes_infinity_and_nan (bytes : List UInt8) :
    «parse_special/1» (decimalBinary bytes) = .ok (specialSyntax bytes) := by
  unfold «parse_special/1» specialSyntax
  rw [sign_produces_unsigned_bytes, Lynx.Except.ok_bind]
  have scanned := ascii_prefix_consumes_matching_bytes (unsignedBytes bytes) [105, 110, 102]
  change («ascii_prefix/2» (decimalBinary (unsignedBytes bytes)) (decimalBinary [105, 110, 102]) >>= _) = _
  rw [scanned, Lynx.Except.ok_bind]
  cases recognized : asciiPrefix (unsignedBytes bytes) [105, 110, 102] with
  | none => simpa [recognized, binaryOrError] using nan_recognizes_optional_signal_and_zero_payload (unsignedBytes bytes)
  | some rest =>
    cases rest with
    | nil =>
      cases sign : negativeSign bytes <;>
        simp [recognized, binaryOrError, decimalBinary, infinityResult, «infinity/1», «infinity_value/1»,
          Term.true, Term.false]
    | cons byte tail =>
      have suffix := ascii_prefix_consumes_matching_bytes (byte :: tail) [105, 110, 105, 116, 121]
      change («ascii_prefix/2» (decimalBinary (byte :: tail)) (decimalBinary [105, 110, 105, 116, 121]) >>= _) = _
      rw [suffix, Lynx.Except.ok_bind]
      cases complete : asciiPrefix (byte :: tail) [105, 110, 105, 116, 121] with
      | none => simp [recognized, complete, binaryOrError]
      | some remaining =>
        cases remaining with
        | nil =>
          cases sign : negativeSign bytes <;>
            simp [recognized, complete, binaryOrError, decimalBinary, infinityResult,
              «infinity/1», «infinity_value/1», Term.true, Term.false]
        | cons first remaining => simp [recognized, complete, binaryOrError, decimalBinary]

theorem nondecimal_binaries_follow_the_special_grammar (bytes : List UInt8)
    (finite : decimalSyntax bytes = false) :
    «parse/1» (decimalBinary bytes) = .ok (specialSyntax bytes) := by
  unfold «parse/1» decimalBinary
  change («decimal_source?/1» (decimalBinary bytes) >>= _) = _
  rw [decimal_grammar_matches_the_byte_scanner, finite, Lynx.Except.ok_bind]
  exact special_parser_recognizes_infinity_and_nan bytes

theorem special_decimal_examples :
    «special_decimal_words_preserve_the_sign_and_reject_nonzero_nan_payloads:ensures/0» = .ok Term.true := by
  unfold «special_decimal_words_preserve_the_sign_and_reject_nonzero_nan_payloads:ensures/0»
  change (do
    let a ← «parse/1» (decimalBinary [45, 105, 78, 102, 73, 110, 73, 116, 89])
    let b ← «parse/1» (decimalBinary [43, 73, 78, 70])
    let c ← «parse/1» (decimalBinary [45, 115, 78, 97, 78, 48, 48, 48])
    let d ← «parse/1» (decimalBinary [115, 78, 97, 78, 48, 48, 49])
    let e ← «parse/1» (decimalBinary [105, 110, 102, 105, 110, 105, 116, 101])
    let f ← «parse/1» (decimalBinary [105, 110, 102, 10])
    «=:=/2» (.tuple #[a, b, c, d, e, f]) _) = _
  simp only [nondecimal_binaries_follow_the_special_grammar [45, 105, 78, 102, 73, 110, 73, 116, 89] (by decide),
    nondecimal_binaries_follow_the_special_grammar [43, 73, 78, 70] (by decide),
    nondecimal_binaries_follow_the_special_grammar [45, 115, 78, 97, 78, 48, 48, 48] (by decide),
    nondecimal_binaries_follow_the_special_grammar [115, 78, 97, 78, 48, 48, 49] (by decide),
    nondecimal_binaries_follow_the_special_grammar [105, 110, 102, 105, 110, 105, 116, 101] (by decide),
    nondecimal_binaries_follow_the_special_grammar [105, 110, 102, 10] (by decide), Lynx.Except.ok_bind]
  rfl

end Elixir.BeamJQ.DecimalInputLawsTest
