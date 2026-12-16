module

public import Elixir.BeamJQ.ArithmeticLawsTest
public import Elixir.BeamJQ.Operators

@[expose] public section

namespace Elixir.BeamJQ.ArithmeticLawsTest

open Lynx (Term)
open Erlang.erlang Elixir.BeamJQ.Operators

def byteString (bytes : List UInt8) : Term :=
  .bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)

theorem bounded_repetition (bytes : List UInt8) (n : Nat) (count : n ≤ 2147483647)
    (fits : bytes.length * n < 2147483639) :
    «copy_string/2» (byteString bytes) (.integer n) =
      .ok (.tuple #[.atom "ok", byteString (List.replicate n bytes).flatten]) := by
  have safe : n = 0 ∨ bytes = [] ∨ n < (2 ^ 64 - 1) / (8 * bytes.length) := by
    by_cases zero : n = 0
    · exact Or.inl zero
    by_cases empty : bytes = []
    · exact Or.inr (Or.inl empty)
    have positive := List.length_pos_iff.mpr empty
    have bounded : (n + 1) * (8 * bytes.length) ≤ 2 ^ 64 - 1 := by
      have size := Nat.le_mul_of_pos_right bytes.length (by omega : 0 < n)
      rw [Nat.mul_comm, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      omega
    exact Or.inr (Or.inr ((Nat.le_div_iff_mul_le (by omega)).mpr bounded))
  have copied := Erlang.binary.copy_count bytes n (by omega) safe
  have allowed : ¬ (2147483639 : Int) ≤ (bytes.length : Int) * n := by
    rw [← Int.natCast_mul]
    omega
  simp [«copy_string/2», byteString, «byte_size/1», ByteArray.size, allowed, copied, Term.false]

theorem zero_copies (string : Term)
    (typed : «zero_repetitions_are_empty:requires/1» string = .ok Term.true) :
    «zero_repetitions_are_empty:ensures/1» string = .ok Term.true := by
  cases string <;> simp [«zero_repetitions_are_empty:requires/1», «is_binary/1», Term.true, Term.false] at typed
  rename_i bytes bits valid
  by_cases aligned : bits = 0
  case neg => simp [aligned] at typed
  subst bits
  obtain ⟨data⟩ := bytes
  have result := bounded_repetition data.toList 0 (by decide) (by simp)
  simp [byteString] at result
  simp [«zero_repetitions_are_empty:ensures/1», result, «=:=/2»]

end Elixir.BeamJQ.ArithmeticLawsTest
