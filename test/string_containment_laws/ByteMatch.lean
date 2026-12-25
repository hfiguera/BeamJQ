module

public import Elixir.BeamJQ.Containment
import all Lynx.Modules.Erlang.binary

@[expose] public section

namespace Elixir.BeamJQ.StringContainmentLawsTest

open Lynx (Term)
open Lynx.Binary (find longest)

def bytesTerm (bytes : List UInt8) : Term :=
  .bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)

theorem find_detects_infix (pattern subject : List UInt8) (nonempty : pattern ≠ []) (offset : Nat) :
    (find [pattern] 0 (offset + subject.length) subject offset).isSome = decide (pattern <:+: subject) := by
  induction subject generalizing offset with
  | nil => simp [find, nonempty]
  | cons head rest ih =>
    have available : ¬offset + (head :: rest).length ≤ offset := by simp
    rw [find, ite_eq_right available, ite_eq_right (Nat.not_lt_zero _), Nat.add_sub_cancel_left]
    by_cases starts : pattern <+: head :: rest
    · have fits : pattern.length ≤ rest.length + 1 := starts.length_le
      simp [longest, starts, fits, List.infix_cons_iff]
    · simp only [longest, List.foldl_cons, List.foldl_nil, List.isPrefixOf_iff_prefix,
        starts, and_false, ite_false]
      rw [show offset + (head :: rest).length = offset + 1 + rest.length by simp; omega]
      simpa [List.infix_cons_iff, starts] using ih (offset + 1)

theorem binary_match_result (subject pattern : List UInt8) (nonempty : pattern ≠ []) :
    Erlang.binary.«match/2» (bytesTerm subject) (bytesTerm pattern) =
      .ok (match find [pattern] 0 subject.length subject 0 with
        | none => .atom "nomatch"
        | some (index, size) => .tuple #[.integer index, .integer size]) := by
  cases pattern with
  | nil => exact (nonempty rfl).elim
  | cons first rest =>
    simp [Erlang.binary.«match/2», Erlang.binary.«match/3», Lynx.Binary.patterns?,
      Lynx.Binary.bytes?, Lynx.Binary.matchScope?, bytesTerm, Term.properList?]
    split <;> simp_all

end Elixir.BeamJQ.StringContainmentLawsTest
