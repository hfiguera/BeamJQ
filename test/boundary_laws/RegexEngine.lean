module

public import Elixir.BeamJQ.RegexEngineLawsTest
public import Elixir.BeamJQ.RegexEngine

@[expose] public section

namespace Elixir.BeamJQ.RegexEngineLawsTest

open Lynx (Term)
open Erlang.erlang Elixir.BeamJQ.RegexEngine

def byteString (bytes : List UInt8) : Term :=
  .bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)

theorem end_boundary (string : Term)
    (typed : «end_of_subject_is_a_boundary:requires/1» string = .ok Term.true) :
    «end_of_subject_is_a_boundary:ensures/1» string = .ok Term.true := by
  cases string <;> simp [«end_of_subject_is_a_boundary:requires/1», «is_binary/1», Term.true, Term.false] at typed
  simp only [«end_of_subject_is_a_boundary:ensures/1», «byte_size/1», Lynx.Except.ok_bind]
  rw [«next_boundary/2».eq_def]
  simp [«continuation?/2», «byte_size/1», Term.isMember, Term.false, Term.true, «=:=/2»]

theorem continuation_byte (bytes : List UInt8) (i : Nat) (within : i < bytes.length) :
    «continuation?/2» (byteString bytes) (.integer i) =
      .ok (if 128 ≤ bytes[i].toNat ∧ bytes[i].toNat ≤ 191 then Term.true else Term.false) := by
  have low : (128 : Int) ≤ (bytes[i].toNat : Int) ↔ 128 ≤ bytes[i].toNat := Int.ofNat_le
  have high : (bytes[i].toNat : Int) ≤ 191 ↔ bytes[i].toNat ≤ 191 := Int.ofNat_le
  have inside : (i : Int) < bytes.length := Int.ofNat_lt.mpr within
  simp [«continuation?/2», byteString, «byte_size/1», ByteArray.size, inside,
    Erlang.binary.at_binary bytes i within, «is_integer/1», low, high]
  split <;> simp_all <;> omega

-- No well-formedness assumption is needed. Skip exactly the consecutive
-- continuation bytes, stopping at the first different byte or the end.
theorem first_boundary (bytes : List UInt8) (start stop : Nat)
    (ordered : start ≤ stop) (fits : stop ≤ bytes.length)
    (skip : ∀ i, start ≤ i → ∀ h : i < stop,
      let b := (bytes[i]'(Nat.lt_of_lt_of_le h fits)).toNat
      128 ≤ b ∧ b ≤ 191)
    (done : ∀ h : stop < bytes.length, ¬ (128 ≤ bytes[stop].toNat ∧ bytes[stop].toNat ≤ 191)) :
    «next_boundary/2» (byteString bytes) (.integer start) = .ok (.integer stop) := by
  rw [«next_boundary/2».eq_def]
  by_cases equal : start = stop
  · subst start
    by_cases within : stop < bytes.length
    · rw [continuation_byte bytes stop within, ite_eq_right (done within)]
      rfl
    · have endPos : stop = bytes.length := by omega
      subst stop
      simp [«continuation?/2», byteString, «byte_size/1», ByteArray.size, Term.isMember,
        Term.false]
  · have next : start < stop := by omega
    rw [continuation_byte bytes start (by omega), ite_eq_left (skip start (by omega) next)]
    have rest := first_boundary bytes (start + 1) stop next fits
      (fun i later => skip i (by omega)) done
    simp [Term.isMember, Term.true] at rest ⊢
    exact rest
termination_by stop - start

end Elixir.BeamJQ.RegexEngineLawsTest
