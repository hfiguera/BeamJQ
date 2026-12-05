module

public import Normalization

@[expose] public section

namespace Elixir.BeamJQ.DecimalInputLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Decimal
open Erlang.erlang

def asciiDigit (byte : UInt8) : Bool := decide (48 ≤ byte.toNat ∧ byte.toNat ≤ 57)

private theorem digit_guard (byte : UInt8) :
    Lynx.Except.andAlso («is_integer/1» (.integer byte.toNat))
      (Lynx.Except.andAlso («>=/2» (.integer byte.toNat) (.integer 48))
        («=</2» (.integer byte.toNat) (.integer 57))) =
      .ok (if asciiDigit byte then Term.true else Term.false) := by
  have low : (48 : Int) ≤ (byte.toNat : Int) ↔ 48 ≤ byte.toNat := Int.ofNat_le
  have high : (byte.toNat : Int) ≤ (57 : Int) ↔ byte.toNat ≤ 57 := Int.ofNat_le
  simp only [«is_integer/1», «>=/2_integers», «=</2_integers», low, high]
  by_cases a : 48 ≤ byte.toNat <;> by_cases b : byte.toNat ≤ 57 <;>
    simp [asciiDigit, a, b, Term.true, Term.false]

private theorem different_byte {a b : UInt8} (h : a ≠ b) :
    (a.toNat : Int) ≠ (b.toNat : Int) :=
  fun eq => h (UInt8.toNat_inj.mp (Int.ofNat_inj.mp eq))

private theorem decimal_not_end (byte : UInt8) (rest : List UInt8) :
    matchEnd (decimalBinary (byte :: rest)) = false := by
  simp [matchEnd, decimalBinary, bitSize, ByteArray.size]

theorem digit_tail_drops_the_maximal_digit_prefix (bytes : List UInt8) :
    «digit_tail/1» (decimalBinary bytes) = .ok (decimalBinary (bytes.dropWhile asciiDigit)) := by
  induction bytes with
  | nil => rw [«digit_tail/1».eq_def]; rfl
  | cons byte rest ih =>
    rw [«digit_tail/1».eq_def]
    simp only [decimal_first_byte, decimal_binary_tail, extract, digit_guard]
    cases digit : asciiDigit byte <;> simp [digit, ih, Term.true, Term.false]

def nonemptyDigitTail : List UInt8 → Option (List UInt8)
  | [] => none
  | byte :: rest => if asciiDigit byte then some (rest.dropWhile asciiDigit) else none

def binaryOrError : Option (List UInt8) → Term
  | none => .atom "error"
  | some rest => decimalBinary rest

theorem required_digit_tail_consumes_a_nonempty_run (bytes : List UInt8) :
    «required_digit_tail/1» (decimalBinary bytes) = .ok (binaryOrError (nonemptyDigitTail bytes)) := by
  cases bytes with
  | nil => rfl
  | cons byte rest =>
    simp only [«required_digit_tail/1», decimal_first_byte, decimal_binary_tail, extract, digit_guard]
    cases digit : asciiDigit byte <;>
      simp [digit, digit_tail_drops_the_maximal_digit_prefix, nonemptyDigitTail, binaryOrError,
        Term.true, Term.false]

def mantissaSuffix (bytes : List UInt8) : Option (List UInt8) :=
  match bytes with
  | 46 :: rest => nonemptyDigitTail rest
  | _ => (nonemptyDigitTail bytes).map fun rest =>
    match rest with
    | 46 :: fraction => fraction.dropWhile asciiDigit
    | _ => rest

theorem mantissa_produces_the_suffix_after_its_digits (bytes : List UInt8) :
    «mantissa_tail/1» (decimalBinary bytes) = .ok (binaryOrError (mantissaSuffix bytes)) := by
  cases bytes with
  | nil => rfl
  | cons byte rest =>
    by_cases dot : byte = 46
    · subst byte
      simp only [«mantissa_tail/1», decimal_first_byte, decimal_binary_tail, extract, mantissaSuffix]
      exact required_digit_tail_consumes_a_nonempty_run rest
    · have notDot : (byte.toNat : Int) ≠ 46 := different_byte (b := 46) dot
      simp only [«mantissa_tail/1», decimal_first_byte, decimal_binary_tail, extract, digit_guard]
      split
      · rename_i matched
        exact (notDot (Term.integer.inj matched)).elim
      · cases digit : asciiDigit byte
        · simp [digit, Term.false, mantissaSuffix, nonemptyDigitTail, binaryOrError, dot]
        · simp [digit, Term.true, mantissaSuffix, nonemptyDigitTail, binaryOrError, dot,
            digit_tail_drops_the_maximal_digit_prefix]
          generalize rest.dropWhile asciiDigit = tail
          cases tail with
          | nil => rfl
          | cons first tail =>
            by_cases point : first = 46
            · subst first
              simp [decimal_first_byte, decimal_binary_tail, digit_tail_drops_the_maximal_digit_prefix]
            · have notPoint : (first.toNat : Int) ≠ 46 := different_byte (b := 46) point
              simp [decimal_first_byte, notPoint, point]

def unsignedBytes : List UInt8 → List UInt8
  | 43 :: rest | 45 :: rest => rest
  | bytes => bytes

private theorem sign_produces_unsigned_bytes (bytes : List UInt8) :
    ∃ negative, «sign/1» (decimalBinary bytes) = .ok (.tuple #[negative, decimalBinary (unsignedBytes bytes)]) := by
  cases bytes with
  | nil => exact ⟨Term.false, rfl⟩
  | cons byte rest =>
    by_cases plus : byte = 43
    · subst byte
      exact ⟨Term.false, strip_positive_sign rest⟩
    · by_cases minus : byte = 45
      · subst byte
        exact ⟨Term.true, strip_negative_sign rest⟩
      · have notPlus : (byte.toNat : Int) ≠ 43 := different_byte (b := 43) plus
        have notMinus : (byte.toNat : Int) ≠ 45 := different_byte (b := 45) minus
        exact ⟨Term.false, by simp [«sign/1», decimal_first_byte, extract, unsignedBytes, notPlus, notMinus, plus, minus, Term.false]⟩

def powerSyntax : List UInt8 → Bool
  | [] => true
  | byte :: rest =>
    (byte == 101 || byte == 69) && (nonemptyDigitTail (unsignedBytes rest) == some [])

theorem exponent_recognizes_only_a_complete_signed_digit_run (bytes : List UInt8) :
    «valid_power?/1» (decimalBinary bytes) = .ok (if powerSyntax bytes then Term.true else Term.false) := by
  cases bytes with
  | nil => rfl
  | cons byte rest =>
    obtain ⟨negative, signed⟩ := sign_produces_unsigned_bytes rest
    have e : (byte.toNat : Int) = 101 ↔ byte = 101  := by
      change (byte.toNat : Int) = ((101 : UInt8).toNat : Int) ↔ _
      exact Int.ofNat_inj.trans UInt8.toNat_inj
    have E : (byte.toNat : Int) = 69 ↔ byte = 69  := by
      change (byte.toNat : Int) = ((69 : UInt8).toNat : Int) ↔ _
      exact Int.ofNat_inj.trans UInt8.toNat_inj
    by_cases lower : byte = 101 <;> by_cases upper : byte = 69 <;>
      simp [«valid_power?/1», decimal_not_end, decimal_first_byte, decimal_binary_tail, extract,
        e, E, lower, upper, signed, required_digit_tail_consumes_a_nonempty_run,
        powerSyntax, Term.true, Term.false]
    all_goals
      cases nonemptyDigitTail (unsignedBytes rest) with
      | none => rfl
      | some tail => cases tail <;> rfl

def decimalSyntax (bytes : List UInt8) : Bool :=
  (mantissaSuffix (unsignedBytes bytes)).any powerSyntax

theorem decimal_grammar_matches_the_byte_scanner (bytes : List UInt8) :
    «decimal_source?/1» (decimalBinary bytes) = .ok (if decimalSyntax bytes then Term.true else Term.false) := by
  obtain ⟨negative, signed⟩ := sign_produces_unsigned_bytes bytes
  rw [«decimal_source?/1», signed, Lynx.Except.ok_bind]
  simp only [mantissa_produces_the_suffix_after_its_digits, Lynx.Except.ok_bind, decimalSyntax]
  have result (suffix : Option (List UInt8)) :
      «valid_power?/1» (binaryOrError suffix) =
        .ok (if suffix.any powerSyntax then Term.true else Term.false) := by
    cases suffix with
    | none => rfl
    | some tail => exact exponent_recognizes_only_a_complete_signed_digit_run tail
  exact result _

theorem decimal_syntax_examples : «decimal_grammar_requires_mantissa_digits_and_complete_exponents:ensures/0» =
    .ok Term.true := by
  unfold «decimal_grammar_requires_mantissa_digits_and_complete_exponents:ensures/0»
  change (do
    let a ← «decimal_source?/1» (decimalBinary [43, 46, 53, 69, 45, 48, 49])
    let b ← «decimal_source?/1» (decimalBinary [49, 50, 46, 101, 43, 50])
    let c ← «decimal_source?/1» (decimalBinary [49, 101, 43])
    let d ← «decimal_source?/1» (decimalBinary [46, 101, 50])
    let e ← «decimal_source?/1» (decimalBinary [48, 49, 10])
    let f ← «decimal_source?/1» (decimalBinary [217, 161])
    «=:=/2» (.tuple #[a, b, c, d, e, f])
      (.tuple #[Term.true, Term.true, Term.false, Term.false, Term.false, Term.false])) = _
  simp only [decimal_grammar_matches_the_byte_scanner, Lynx.Except.ok_bind]
  rfl

end Elixir.BeamJQ.DecimalInputLawsTest
