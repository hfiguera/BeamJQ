module

public import Validation
public import Elixir.String

@[expose] public section

namespace Elixir.BeamJQ.URIFormatLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Format Erlang.erlang

def hexByte (nibble : Nat) : UInt8 := UInt8.ofNat (hexCode nibble)

private theorem hex_byte_value (nibble : Nat) (lt : nibble < 16) :
    (hexByte nibble).toNat = hexCode nibble := by
  apply UInt8.toNat_ofNat_of_lt'
  unfold hexCode UInt8.size
  split <;> omega

private theorem escaped_hex_is_a_digit (nibble : Nat) (lt : nibble < 16) :
    hexDigit (hexByte nibble) = true := by
  unfold hexDigit
  rw [hex_byte_value nibble lt, hexCode]
  split <;> (apply decide_eq_true_eq.mpr; omega)

private theorem unreserved_is_not_percent (byte : UInt8) (unescaped : unreserved byte.toNat = true) :
    byte ≠ 37 := by
  intro eq
  subst byte
  have noPercent : unreserved ((37 : UInt8).toNat : Int) = false := by decide
  rw [noPercent] at unescaped
  contradiction

private theorem nibble_class (nibble : Nat) (lt : nibble < 16) :
    (¬ ((97 : Int) ≤ (hexByte nibble).toNat ∧ ((hexByte nibble).toNat : Int) ≤ 102)) ∧
      (((65 : Int) ≤ (hexByte nibble).toNat ∧ ((hexByte nibble).toNat : Int) ≤ 70) ↔ 9 < nibble) ∧
      (((48 : Int) ≤ (hexByte nibble).toNat ∧ ((hexByte nibble).toNat : Int) ≤ 57) ↔ nibble ≤ 9) := by
  rw [hex_byte_value nibble lt, hexCode]
  split <;> omega

private theorem one_segment (bytes : List UInt8) :
    binarySegment (uriBinary bytes) (.atom "all") 8 = .ok (uriBinary bytes) := binarySegment_aligned _

private theorem before_pct_copies_octet (dispatch : Lynx.Dispatcher) (byte : UInt8)
    (rest acc : List UInt8) (notPct : byte ≠ 37) :
    Elixir.URI.«unpercent/3» dispatch (uriBinary (byte :: rest)) (uriBinary acc) Term.false =
      Elixir.URI.«unpercent/3» dispatch (uriBinary rest) (uriBinary (acc ++ [byte])) Term.false := by
  have different : (byte.toNat : Int) ≠ 37 := by
    intro h
    exact notPct (UInt8.toNat_inj.mp (Int.ofNat_inj.mp h))
  rw [Elixir.URI.«unpercent/3».eq_def]
  simp [Term.false, uri_next_byte, extract, full_byte_tail, different, one_segment,
    segment_byte, Except.bind, concatenates]

private theorem upper_hex_recovers_the_nibble (nibble : Nat) (upper : 9 < nibble) :
    ((if nibble ≤ 9 then nibble + 48 else nibble + 55 : Nat) : Int) - 65 + 10 = (nibble : Int) := by
  simp [Nat.not_le.mpr upper]
  omega

private theorem decodes_an_encoded_octet (dispatch : Lynx.Dispatcher) (byte : UInt8)
    (rest acc : List UInt8) :
    Elixir.URI.«unpercent/3» dispatch
      (uriBinary (37 :: hexByte (byte.toNat / 16) :: hexByte (byte.toNat % 16) :: rest))
      (uriBinary acc) Term.false =
      Elixir.URI.«unpercent/3» dispatch (uriBinary rest) (uriBinary (acc ++ [byte])) Term.false := by
  have hiLt : byte.toNat / 16 < 16 := by have := byte.toNat_lt; omega
  have loLt : byte.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  obtain ⟨hiLower, hiUpper, hiDigit⟩ := nibble_class (byte.toNat / 16) hiLt
  obtain ⟨loLower, loUpper, loDigit⟩ := nibble_class (byte.toNat % 16) loLt
  have shifted : «bsl/2» (.integer ((byte.toNat : Int) / 16)) (.integer 4) =
      .ok (.integer ((byte.toNat : Int) / 16 * 16)) := by
    simp [«bsl/2», Int.shiftLeft_eq]
  have rebuild : (byte.toNat : Int) / 16 * 16 + (byte.toNat : Int) % 16 = byte.toNat := by omega
  rw [Elixir.URI.«unpercent/3».eq_def]
  simp only [Term.false, uri_next_byte, extract, full_byte_tail, range_matches, hiLower, hiUpper, hiDigit,
    loLower, loUpper, loDigit]
  by_cases high : byte.toNat / 16 ≤ 9 <;> by_cases low : byte.toNat % 16 ≤ 9 <;>
    simp_all [truth, Term.true, Term.false, hex_byte_value _ hiLt, hex_byte_value _ loLt, hexCode,
      one_segment, Except.bind]
  all_goals
    simp (disch := omega) [upper_hex_recovers_the_nibble, shifted, rebuild, segment_byte,
      concatenates]

theorem native_uri_decoder_undoes_percent_encoding (dispatch : Lynx.Dispatcher)
    (bytes acc : List UInt8) :
    Elixir.URI.«unpercent/3» dispatch (uriBinary (bytes.flatMap escapedOctet)) (uriBinary acc) Term.false =
      .ok (uriBinary (acc ++ bytes)) := by
  induction bytes generalizing acc with
  | nil =>
    rw [Elixir.URI.«unpercent/3».eq_def]
    have endMatch : matchEnd (uriBinary []) = true := by decide
    simp [Term.false, extract, empty_has_no_byte, endMatch]
  | cons byte rest ih =>
    simp only [List.flatMap_cons, escapedOctet]
    cases flag : unreserved byte.toNat
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      change Elixir.URI.«unpercent/3» dispatch
        (uriBinary (37 :: hexByte (byte.toNat / 16) :: hexByte (byte.toNat % 16) :: rest.flatMap escapedOctet))
        (uriBinary acc) Term.false = _
      rw [decodes_an_encoded_octet]
      simpa [List.append_assoc] using ih (acc ++ [byte])
    · simp only [↓reduceIte, List.singleton_append]
      rw [before_pct_copies_octet _ _ _ _ (unreserved_is_not_percent byte flag)]
      simpa [List.append_assoc] using ih (acc ++ [byte])

private theorem encoded_uri_has_valid_escape_syntax (bytes : List UInt8) :
    uriEscapeSyntax (bytes.flatMap escapedOctet) = true := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    simp only [List.flatMap_cons, escapedOctet]
    cases flag : unreserved byte.toNat
    · have high : byte.toNat / 16 < 16 := by have := byte.toNat_lt; omega
      have low : byte.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
      change uriEscapeSyntax ([37, hexByte (byte.toNat / 16), hexByte (byte.toNat % 16)] ++
        rest.flatMap escapedOctet) = true
      simp [uriEscapeSyntax, escaped_hex_is_a_digit _ high, escaped_hex_is_a_digit _ low, ih]
    · change uriEscapeSyntax ([byte] ++ rest.flatMap escapedOctet) = true
      rw [plain_prefix_does_not_affect_syntax _ _ (by simpa using Ne.symm (unreserved_is_not_percent byte flag))]
      exact ih

theorem uri_decoder_returns_the_source_for_valid_utf8 (bytes : List UInt8) (depth : Nat)
    (utf8 : Elixir.String.«valid?/1» (uriBinary bytes) = .ok Term.true) :
    «decode_uri/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (uriBinary (bytes.flatMap escapedOctet)) = .ok (.tuple #[.atom "ok", uriBinary bytes]) := by
  have decoded : Elixir.URI.«decode/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (uriBinary (bytes.flatMap escapedOctet)) = .ok (uriBinary bytes) := by
    exact native_uri_decoder_undoes_percent_encoding _ bytes []
  rw [«decode_uri/1»]
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, uri_validation_checks_every_percent_escape,
    encoded_uri_has_valid_escape_syntax, truth, Term.true, decoded, utf8]
  rfl

theorem uri_format_round_trip (bytes : List UInt8) (depth : Nat)
    (utf8 : Elixir.String.«valid?/1» (uriBinary bytes) = .ok Term.true) :
    let dispatch := Lynx.Dispatcher.ofTable Erlang.program.fun_table depth
    ∃ encoded : Term,
      «run/2» dispatch (uriBinary [117, 114, 105]) (uriBinary bytes) =
        .ok (.tuple #[.atom "ok", encoded]) ∧
      «run/2» dispatch (uriBinary [117, 114, 105, 100]) encoded =
        .ok (.tuple #[.atom "ok", uriBinary bytes]) := by
  refine ⟨uriBinary (bytes.flatMap escapedOctet), uri_format_matches_percent_encoding depth bytes, ?_⟩
  change «decode_uri/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
    (uriBinary (bytes.flatMap escapedOctet)) = _
  exact uri_decoder_returns_the_source_for_valid_utf8 bytes depth utf8

set_option maxRecDepth 4096 in
theorem uri_example (text : Term)
    (required : «uri_encoding_preserves_unreserved_bytes_and_encodes_utf8_bytewise:requires/1» text = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
    Lynx.apply «uri_encoding_preserves_unreserved_bytes_and_encodes_utf8_bytewise:ensures/1»
      Erlang.program.fun_table depth text = .ok Term.true := by
  unfold «uri_encoding_preserves_unreserved_bytes_and_encodes_utf8_bytewise:requires/1» at required
  have typed := required
  cases text <;> simp [«is_binary/1», Lynx.Term.true, Lynx.Term.false] at typed
  rename_i bytes bits valid
  by_cases aligned : bits = 0
  case neg => simp [aligned] at typed
  subst bits
  obtain ⟨data⟩ := bytes
  refine ⟨0, ?_⟩
  intro depth _
  unfold Lynx.apply «uri_encoding_preserves_unreserved_bytes_and_encodes_utf8_bytewise:ensures/1»
  change (Elixir.BeamJQ.Format.«run/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
    (uriBinary [117, 114, 105]) (uriBinary [97, 90, 48, 126, 45, 95, 46, 32, 43, 47, 195, 169, 0]) >>= _) = _
  rw [uri_format_matches_percent_encoding, Lynx.Except.ok_bind]
  apply (Lynx.Except.andAlso_eq_true _ _ _).mpr
  constructor
  · exact «=:=/2_self» _
  change (Elixir.BeamJQ.Format.«run/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
    (uriBinary [117, 114, 105]) (uriBinary data.toList) >>= _) = _
  rw [uri_format_matches_percent_encoding, Lynx.Except.ok_bind]
  change «valid_uri_escapes?/1» (uriBinary (data.toList.flatMap escapedOctet)) = _
  rw [uri_validation_checks_every_percent_escape, encoded_uri_has_valid_escape_syntax]
  rfl

theorem uri_round_trip_example (text : Term)
    (required : «uri_decoding_reads_back_encoded_utf8_and_nul:requires/1» text = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
    Lynx.apply «uri_decoding_reads_back_encoded_utf8_and_nul:ensures/1»
      Erlang.program.fun_table depth text = .ok Term.true := by
  unfold «uri_decoding_reads_back_encoded_utf8_and_nul:requires/1» at required
  obtain ⟨typed, utf8⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp required
  cases text <;> simp [«is_binary/1», Lynx.Term.true, Lynx.Term.false] at typed
  rename_i bytes bits valid
  by_cases aligned : bits = 0
  case neg => simp [aligned] at typed
  subst bits
  obtain ⟨data⟩ := bytes
  refine ⟨0, ?_⟩
  intro depth _
  have valid : Elixir.String.«valid?/1» (uriBinary [195, 169, 43, 47, 0]) = .ok Term.true := by cbv
  unfold Lynx.apply «uri_decoding_reads_back_encoded_utf8_and_nul:ensures/1»
  change («decode_uri/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (uriBinary ([195, 169, 43, 47, 0].flatMap escapedOctet)) >>= _) = _
  rw [uri_decoder_returns_the_source_for_valid_utf8 _ _ valid, Lynx.Except.ok_bind]
  apply (Lynx.Except.andAlso_eq_true _ _ _).mpr
  constructor
  · exact «=:=/2_self» _
  change (Elixir.BeamJQ.Format.«run/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
    (uriBinary [117, 114, 105]) (uriBinary data.toList) >>= _) = _
  rw [uri_format_matches_percent_encoding, Lynx.Except.ok_bind]
  change (Elixir.BeamJQ.Format.«decode_uri/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
    (uriBinary (data.toList.flatMap escapedOctet)) >>= _) = _
  have checked : Elixir.String.«valid?/1» (uriBinary data.toList) = .ok Term.true := by
    simpa [uriBinary] using utf8
  rw [uri_decoder_returns_the_source_for_valid_utf8 _ _ checked, Lynx.Except.ok_bind]
  simp [uriBinary]

end Elixir.BeamJQ.URIFormatLawsTest
