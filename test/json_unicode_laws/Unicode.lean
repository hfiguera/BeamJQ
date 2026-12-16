module

public import Elixir.BeamJQ.JSONUnicodeLawsTest
public import Elixir.BeamJQ.JSON.Parser
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.JSONUnicodeLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.JSON.Parser
open Erlang.erlang

private theorem integer_range_guard (low high value : Int) :
    Lynx.Except.andAlso («is_integer/1» (.integer value))
      (Lynx.Except.andAlso («>=/2» (.integer value) (.integer low)) («=</2» (.integer value) (.integer high))) =
      .ok (if low ≤ value ∧ value ≤ high then Term.true else Term.false) := by
  by_cases lo : low ≤ value <;> by_cases hi : value ≤ high <;>
    simp [«is_integer/1», lo, hi, Term.true, Term.false]

def asciiNibble (byte : Int) : Int :=
  if 48 ≤ byte ∧ byte ≤ 57 then byte - 48
  else if 65 ≤ byte ∧ byte ≤ 70 then byte - 55
  else if 97 ≤ byte ∧ byte ≤ 102 then byte - 87
  else -1

theorem hexadecimal_nibble_decodes_ascii (byte : Int) :
    «hex_digit/1» (.integer byte) = .ok (.integer (asciiNibble byte)) := by
  simp only [«hex_digit/1», integer_range_guard]
  by_cases numeric : 48 ≤ byte ∧ byte ≤ 57
  · simp [asciiNibble, numeric, Term.true]
  · by_cases upper : 65 ≤ byte ∧ byte ≤ 70
    · simp [asciiNibble, numeric, upper, Term.false, Term.true]
      omega
    · by_cases lower : 97 ≤ byte ∧ byte ≤ 102
      · simp [asciiNibble, numeric, upper, lower, Term.false, Term.true]
        omega
      · simp [asciiNibble, numeric, upper, lower, Term.false]

def escapeBytes (bytes : List UInt8) : Term :=
  .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

private theorem first_byte (byte : UInt8) (tail : List UInt8) :
    matchInteger (escapeBytes (byte :: tail)) (.integer 8) 1 false false =
      some (.integer byte.toNat, escapeBytes tail) := matchInteger_byte byte tail _

private theorem empty_escape : matchEnd (escapeBytes []) = true := by rfl

private theorem binary_tail (bytes : List UInt8) : matchTail (escapeBytes bytes) (.atom "all") 8 = true := by
  simp [matchTail, escapeBytes, bitSize]
  split <;> simp

def hexWord (a b c d : UInt8) : Term :=
  let x := asciiNibble a.toNat
  let y := asciiNibble b.toNat
  let z := asciiNibble c.toNat
  let w := asciiNibble d.toNat
  if x < 0 ∨ y < 0 ∨ z < 0 ∨ w < 0 then .atom "error"
  else .tuple #[.atom "ok", .integer (x * 4096 + y * 256 + z * 16 + w)]

theorem four_hexadecimal_bytes_decode_base16 (a b c d : UInt8) :
    «hex_value/1» (escapeBytes [a, b, c, d]) = .ok (hexWord a b c d) := by
  simp only [«hex_value/1», first_byte, extract, empty_escape, hexadecimal_nibble_decodes_ascii,
    hexWord, «</2_integers», Lynx.Except.ok_bind]
  by_cases x : asciiNibble a.toNat < 0 <;> by_cases y : asciiNibble b.toNat < 0 <;>
    by_cases z : asciiNibble c.toNat < 0 <;> by_cases w : asciiNibble d.toNat < 0 <;>
    simp [x, y, z, w, Term.true, Term.false] <;> omega

theorem leading_bom_preserves_every_payload_byte (rest : List UInt8) :
    «strip_bom/1» (escapeBytes (239 :: 187 :: 191 :: rest)) = .ok (escapeBytes rest) := by
  simp only [«strip_bom/1», first_byte, extract]
  rw [binary_tail]
  rfl

def supplementaryScalar (high low : Int) : Int :=
  65536 + (high - 55296) * 1024 + low - 56320

theorem surrogate_pair_produces_a_supplementary_scalar (high low : Int)
    (highHalf : 55296 ≤ high ∧ high ≤ 56319) (lowHalf : 56320 ≤ low ∧ low ≤ 57343) :
    65536 ≤ supplementaryScalar high low ∧ supplementaryScalar high low ≤ 1114111 := by
  unfold supplementaryScalar
  omega

theorem unpaired_low_surrogate_preserves_the_suffix (dispatch : Lynx.Dispatcher) (low : Int) (suffix state : Term)
    (lowHalf : 56320 ≤ low ∧ low ≤ 57343) :
    «read_surrogate/3» dispatch (.integer low) suffix state = .ok (.tuple #[.integer 65533, suffix]) := by
  have notHigh : ¬ (55296 ≤ low ∧ low ≤ 56319) := by omega
  simp only [«read_surrogate/3», integer_range_guard, ite_eq_right notHigh, ite_eq_left lowHalf,
    Lynx.Except.guard_ok, Term.true, Term.false]
  rfl

private theorem surrogate_introducer (tail : List Bool) :
    matchInteger (ofBits (integerBits (23669 : Int) 16 false ++ tail)) (.integer 16) 1 false false =
      some (.integer 23669, ofBits tail) := by
  have matched := matchInteger_prefix (integerBits (23669 : Int) 16 false) tail
  have decoded : decodeInteger (integerBits (23669 : Int) 16 false) false = 23669 := by decide
  simpa [decoded] using matched

private theorem four_byte_prefix {head tail : List Bool} (width : head.length = 32) :
    matchBinary (ofBits (head ++ tail)) (.integer 4) 8 = some (ofBits head, ofBits tail) := by
  simp only [matchBinary_eq_bitwise, ofBits, pack_toBits]
  simp [← width]

private theorem suffix_is_binary {bits : List Bool} (aligned : bits.length % 8 = 0) :
    matchTail (ofBits bits) (.atom "all") 8 = true := by
  change (bitSize (pack bits) _ % 8 == 0) = true
  rw [pack_bitSize, aligned]
  rfl

theorem paired_surrogates_preserve_the_suffix_and_produce_a_scalar (dispatch : Lynx.Dispatcher)
    (high low : Int) (state : Term) {hex suffix : List Bool}
    (highHalf : 55296 ≤ high ∧ high ≤ 56319) (lowHalf : 56320 ≤ low ∧ low ≤ 57343)
    (width : hex.length = 32) (aligned : suffix.length % 8 = 0)
    (read : «hex_value/1» (ofBits hex) = .ok (.tuple #[.atom "ok", .integer low])) :
    «read_surrogate/3» dispatch (.integer high)
      (ofBits (integerBits (23669 : Int) 16 false ++ (hex ++ suffix))) state =
      .ok (.tuple #[.integer (supplementaryScalar high low), ofBits suffix]) := by
  simp only [«read_surrogate/3», integer_range_guard, ite_eq_left highHalf, ite_eq_left lowHalf,
    Lynx.Except.guard_ok, Term.true, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
    surrogate_introducer, extract, four_byte_prefix width, suffix_is_binary aligned,
    read, «-/2_integers», «*/2_integers», «+/2_integers», supplementaryScalar]

theorem hex_examples (upper : Term) (choice : upper = Term.true ∨ upper = Term.false) :
    «hexadecimal_escape_accepts_both_cases_and_rejects_other_bytes:ensures/1» upper = .ok Term.true := by
  rcases choice with rfl | rfl <;> cbv

theorem surrogate_examples (state : Term) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «surrogate_pairs_decode_the_full_supplementary_range:ensures/1»
        Erlang.program.fun_table depth state = .ok Term.true := by
  exact ⟨0, by intro depth _; cbv⟩

theorem bom_examples (payload : Term)
    (typed : «bom_is_removed_only_at_the_beginning:requires/1» payload = .ok Term.true) :
    «bom_is_removed_only_at_the_beginning:ensures/1» payload = .ok Term.true := by
  cases payload <;> simp [«bom_is_removed_only_at_the_beginning:requires/1»,
    «is_binary/1», Term.true, Term.false] at typed
  rename_i bytes bits valid
  by_cases aligned : bits = 0
  case neg => simp [aligned] at typed
  subst bits
  obtain ⟨data⟩ := bytes
  have mark : integerSegment (.integer 15711167) (.integer 24) 1 false =
      .ok (escapeBytes [239,187,191]) := rfl
  have join (tail : List UInt8) : append (escapeBytes [239,187,191]) (escapeBytes tail) =
      .ok (escapeBytes (239 :: 187 :: 191 :: tail)) := append_bytes [239,187,191] tail
  have checked := leading_bom_preserves_every_payload_byte data.toList
  have joined := join data.toList
  simp [escapeBytes] at joined checked mark
  simp [«bom_is_removed_only_at_the_beginning:ensures/1», mark, binarySegment_aligned, Except.bind, joined, checked]
  exact «=:=/2_self» _

end Elixir.BeamJQ.JSONUnicodeLawsTest
