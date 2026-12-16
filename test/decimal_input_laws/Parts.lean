module

import all Lynx.Modules.Erlang.binary
import all Lynx.Modules.Erlang.erlang.Conversions
public import Syntax

@[expose] public section

namespace Elixir.BeamJQ.DecimalInputLawsTest

open Lynx (Term)
open Lynx.Binary
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Decimal
open Erlang.erlang
open Erlang.binary

private def exponentMarkers : List (List UInt8) := [[101], [69]]

def exponentPatterns : Term := Term.list [decimalBinary [101], decimalBinary [69]]

private theorem seeing_an_exponent_marker (first : UInt8) (rest : List UInt8) (room : Nat) :
    longest exponentMarkers (first :: rest) room =
      (if 1 ≤ room ∧ (first = 101 ∨ first = 69) then some 1 else none) := by
  by_cases lower : first = 101 <;> by_cases upper : first = 69 <;> by_cases enough : 1 ≤ room <;>
    simp [exponentMarkers, longest, lower, upper, enough, Ne.symm]

private theorem no_exponent_marker (bytes : List UInt8) (high offset : Nat)
    (lower : 101 ∉ bytes) (upper : 69 ∉ bytes) :
    find exponentMarkers 0 high bytes offset = none := by
  induction bytes generalizing offset with
  | nil => rfl
  | cons byte tail ih =>
    simp only [List.mem_cons, not_or] at lower upper
    rw [find, seeing_an_exponent_marker]
    simp [Ne.symm lower.1, Ne.symm upper.1, ih (offset + 1) lower.2 upper.2]

private theorem first_exponent_marker
    (before after : List UInt8) (mark : UInt8) (high offset : Nat)
    (lower : 101 ∉ before) (upper : 69 ∉ before)
    (which : mark = 101 ∨ mark = 69) (fits : offset + before.length < high) :
    find exponentMarkers 0 high (before ++ mark :: after) offset =
      some (offset + before.length, 1) := by
  induction before generalizing offset with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at fits
    have enough : 1 ≤ high - offset := by omega
    simp [find, seeing_an_exponent_marker, Nat.not_le.mpr fits, which, enough]
  | cons byte tail ih =>
    simp only [List.mem_cons, not_or] at lower upper
    have earlier : ¬ high ≤ offset := by omega
    have next : offset + 1 + tail.length < high := by simp only [List.length_cons] at fits; omega
    simp [find, seeing_an_exponent_marker, Ne.symm lower.1, Ne.symm upper.1, earlier,
      ih (offset + 1) lower.2 upper.2 next, Nat.add_assoc]
    omega

theorem split_at_first_exponent_marker (before after : List UInt8) (mark : UInt8)
    (lower : 101 ∉ before) (upper : 69 ∉ before) (which : mark = 101 ∨ mark = 69) :
    Erlang.binary.«split/2» (decimalBinary (before ++ mark :: after)) exponentPatterns =
      .ok (Term.list [decimalBinary before, decimalBinary after]) := by
  have found := first_exponent_marker before after mark (before ++ mark :: after).length 0
    lower upper which (by simp)
  obtain ⟨fuel, size⟩ : ∃ fuel, (before ++ mark :: after).length = fuel + 1 := ⟨_, by simp; rfl⟩
  let representation := before ++ mark :: after
  change Erlang.binary.«split/2» (decimalBinary representation) exponentPatterns = _
  have extractBytes : bytes? (decimalBinary representation) = some representation :=
    bytes?_binary _
  have patterns : patterns? exponentPatterns = some exponentMarkers := rfl
  change find exponentMarkers 0 representation.length representation 0 = _ at found
  change representation.length = fuel + 1 at size
  simp only [Erlang.binary.«split/2», Erlang.binary.«split/3», extractBytes, patterns,
    Term.properList?, splitOptions?, Option.bind_some]
  rw [size] at found ⊢
  simp [parts, found, representation, binary_eq, decimalBinary]

theorem split_preserves_an_exponentless_mantissa (bytes : List UInt8)
    (lower : 101 ∉ bytes) (upper : 69 ∉ bytes) :
    Erlang.binary.«split/2» (decimalBinary bytes) exponentPatterns = .ok (Term.list [decimalBinary bytes]) := by
  have found := no_exponent_marker bytes bytes.length 0 lower upper
  have extractBytes : bytes? (decimalBinary bytes) = some bytes :=
    bytes?_binary _
  have patterns : patterns? exponentPatterns = some exponentMarkers := rfl
  simp only [Erlang.binary.«split/2», Erlang.binary.«split/3», extractBytes, patterns,
    Term.properList?, splitOptions?, Option.bind_some]
  generalize bytes.length = length at found ⊢
  cases length <;> simp [parts, found, binary_eq, decimalBinary]

def normalizedCoefficient (bytes : List UInt8) : Term :=
  decimalBinary (match bytes.dropWhile (· == 48) with | [] => [48] | significant => significant)

def decimalComponents (bytes : List UInt8) (exponent : Int) (negative : Bool) : Term :=
  .tuple #[normalizedCoefficient bytes, .integer exponent, if negative then Term.true else Term.false]

private theorem coefficient_append (whole fraction : List UInt8) :
    append (decimalBinary whole) (decimalBinary fraction) = .ok (decimalBinary (whole ++ fraction)) :=
  append_bytes whole fraction

theorem parts_combine_coefficient_scale_and_sign (source mantissa whole : List UInt8)
    (fraction power : Option (List UInt8)) (exponent : Int)
    (splitPower : Erlang.binary.«split/2» (decimalBinary (unsignedBytes source)) exponentPatterns =
      .ok (Term.list (decimalBinary mantissa :: power.toList.map decimalBinary)))
    (splitDot : Erlang.binary.«split/2» (decimalBinary mantissa) (decimalBinary [46]) =
      .ok (Term.list (decimalBinary whole :: fraction.toList.map decimalBinary)))
    (readPower : «parse_exponent/1» (decimalBinary (power.getD [48])) = .ok (.integer exponent)) :
    «parts/1» (decimalBinary source) =
      .ok (decimalComponents (whole ++ fraction.getD []) (exponent - (fraction.getD []).length)
        (negativeSign source)) := by
  unfold «parts/1»
  rw [sign_produces_unsigned_bytes, Lynx.Except.ok_bind]
  change (Erlang.binary.«split/2» (decimalBinary (unsignedBytes source)) exponentPatterns >>= _) = _
  rw [splitPower, Lynx.Except.ok_bind]
  change (Erlang.binary.«split/2» (decimalBinary mantissa) (decimalBinary [46]) >>= _) = _
  rw [splitDot, Lynx.Except.ok_bind]
  have assembled (frac expBytes : List UInt8)
      (parsed : «parse_exponent/1» (decimalBinary expBytes) = .ok (.integer exponent)) :
      (do
        let value ← «parse_exponent/1» (decimalBinary expBytes)
        let length ← «byte_size/1» (decimalBinary frac)
        let power ← «-/2» value length
        let digits ← (binarySegment (decimalBinary whole) (.atom "all") 8).bind fun left =>
          (binarySegment (decimalBinary frac) (.atom "all") 8).bind fun right => append left right
        let coefficient ← «coefficient/1» digits
        pure (Term.tuple #[coefficient, power, if negativeSign source then Term.true else Term.false])) =
        .ok (decimalComponents (whole ++ frac) (exponent - frac.length) (negativeSign source)) := by
    have count : «byte_size/1» (decimalBinary frac) = .ok (.integer frac.length) := by
      simp [decimalBinary, «byte_size/1», ByteArray.size]
    have segment (bytes : List UInt8) : binarySegment (decimalBinary bytes) (.atom "all") 8 =
        .ok (decimalBinary bytes) := binarySegment_aligned _
    simp only [parsed, count, «-/2_integers», segment, Except.bind, Lynx.Except.ok_bind, coefficient_append,
      normalize_coefficient_preserves_the_significant_digits, Lynx.Except.pure_eq_ok,
      decimalComponents, normalizedCoefficient]
    rfl
  cases fraction <;> cases power <;> exact assembled _ _ readPower

end Elixir.BeamJQ.DecimalInputLawsTest
