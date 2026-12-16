module

public import Elixir.BeamJQ.Decimal
import all Lynx.Term.Bitstring.Matching

@[expose] public section

namespace Elixir.BeamJQ.DecimalComparisonLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Decimal
open Erlang.erlang

def coefficient (bytes : List UInt8) : Term :=
  .bitstring ⟨bytes.toArray⟩ 0 (valid_aligned _)

def cachedDecimal (bytes : List UInt8) (exponent : Int) (negative : Bool) (cache : Term) : Term :=
  .tuple #[.atom "decimal", coefficient bytes, .integer exponent,
    if negative then Term.true else Term.false, cache]

theorem coefficient_bytes (bytes : List UInt8) :
    «byte_size/1» (coefficient bytes) = .ok (.integer bytes.length) := by
  simp [«byte_size/1», coefficient, ByteArray.size]

theorem captures_prefix (before after : List UInt8) :
    matchBinary (coefficient (before ++ after)) (.integer before.length) 8 =
      some (coefficient before, coefficient after) := by
  simp only [coefficient, matchBinary_eq_bitwise, toBits_append, Int.toNat_natCast]
  have prefixBits : before.flatMap (fun b => (List.range 8).map fun i => b.toBitVec.getMsbD i) =
      toBits ⟨before.toArray⟩ 0 := by
    have empty : toBits ⟨([] : List UInt8).toArray⟩ 0 = [] := rfl
    simpa only [List.append_nil, empty] using (toBits_append before []).symm
  rw [prefixBits]
  have length : (toBits ⟨before.toArray⟩ 0).length = before.length * 8 := by
    simp [toBits_length_aligned, ByteArray.size]
  rw [← length]
  have enough : (toBits ⟨before.toArray⟩ 0).length ≤
      (toBits ⟨before.toArray⟩ 0 ++ toBits ⟨after.toArray⟩ 0).length := by
    rw [List.length_append]
    exact Nat.le_add_right _ _
  have fits : 0 ≤ (before.length : Int) ∧ 1 ≤ (8 : Nat) ∧ 8 ≤ 256 ∧ _ :=
    ⟨Int.natCast_nonneg _, by decide, by decide, enough⟩
  rw [ite_eq_left fits, List.take_left, List.drop_left, ofBits_toBits_aligned, ofBits_toBits_aligned]

private theorem trims_last_byte (before : List UInt8) (last : UInt8) :
    «trim_coefficient_zeros/1» (coefficient (before ++ [last])) =
      if last = 48 then «trim_coefficient_zeros/1» (coefficient before)
      else .ok (coefficient (before ++ [last])) := by
  conv => lhs; rw [«trim_coefficient_zeros/1».eq_def]
  rw [coefficient_bytes, Lynx.Except.ok_bind]
  have size : «-/2» (.integer ((before ++ [last]).length : Nat)) (.integer 1) =
      .ok (.integer before.length) := by simp [«-/2_integers»]
  rw [size, Lynx.Except.ok_bind, captures_prefix before [last]]
  simp only [extract]
  have byte : matchInteger (coefficient [last]) (.integer 8) 1 false false =
      some (.integer last.toNat, coefficient []) :=
    matchInteger_byte last [] _
  rw [byte]
  by_cases zero : last = 48
  · subst last
    rfl
  · have different : (last.toNat : Int) ≠ 48 := by
      intro equal
      apply zero
      apply UInt8.toNat_inj.mp
      exact Int.ofNat_inj.mp equal
    rw [ite_eq_right zero]
    change (match Term.integer last.toNat with
      | .integer 48 => «trim_coefficient_zeros/1» (coefficient before)
      | _ => .ok (coefficient (before ++ [last]))) = _
    split
    · rename_i _ matched
      exact (different (Term.integer.inj matched)).elim
    · rfl

def trimmedBytes (bytes : List UInt8) : List UInt8 :=
  (bytes.reverse.dropWhile (· == 48)).reverse

theorem trims_only_trailing_zero_bytes (bytes : List UInt8) :
    «trim_coefficient_zeros/1» (coefficient bytes) = .ok (coefficient (trimmedBytes bytes)) := by
  have reverse_form (reversed : List UInt8) :
      «trim_coefficient_zeros/1» (coefficient reversed.reverse) =
        .ok (coefficient ((reversed.dropWhile (· == 48)).reverse)) := by
    induction reversed with
    | nil => rw [«trim_coefficient_zeros/1».eq_def]; rfl
    | cons last before ih =>
      rw [List.reverse_cons, trims_last_byte]
      by_cases zero : last = 48
      · subst last
        simpa using ih
      · have noMatch : (last == (48 : UInt8)) = false := by simpa using zero
        simp [zero, noMatch]
  simpa [trimmedBytes] using reverse_form bytes.reverse

end Elixir.BeamJQ.DecimalComparisonLawsTest
