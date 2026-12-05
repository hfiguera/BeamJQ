module

public import FiniteOperations

@[expose] public section

namespace Elixir.BeamJQ.ArithmeticLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Erlang.erlang

theorem null_addition_law (value : Term) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «adding_to_null_preserves_any_value:ensures/1» Erlang.program.fun_table depth value =
        .ok Term.true := by
  refine ⟨0, fun depth _ => ?_⟩
  unfold Lynx.apply «adding_to_null_preserves_any_value:ensures/1»
  change «=:=/2» (.tuple #[.atom "ok", value]) (.tuple #[.atom "ok", value]) = _
  simp [«=:=/2»]

private theorem bytes_of (term : Term) (binary : «is_binary/1» term = .ok Term.true) :
    ∃ (bytes : ByteArray) (valid : Valid bytes 0), term = .bitstring bytes 0 valid := by
  cases term <;> try (simp [«is_binary/1», Term.true, Term.false] at binary; done)
  case bitstring bytes last valid =>
    obtain ⟨last, inRange⟩ := last
    cases last with
    | zero => exact ⟨bytes, valid, rfl⟩
    | succ last => simp [«is_binary/1», Term.true, Term.false] at binary

theorem binary_concatenation_law (left right : Term)
    (required : «addition_concatenates_binary_strings:requires/2» left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «addition_concatenates_binary_strings:ensures/2» Erlang.program.fun_table depth left right =
        .ok Term.true := by
  simp only [«addition_concatenates_binary_strings:requires/2», Lynx.Except.andAlso_eq_true, Term.true] at required
  obtain ⟨left, leftValid, rfl⟩ := bytes_of left required.1
  obtain ⟨right, rightValid, rfl⟩ := bytes_of right required.2
  refine ⟨0, fun depth _ => ?_⟩
  unfold Lynx.apply «addition_concatenates_binary_strings:ensures/2» Elixir.BeamJQ.Operators.«binary/3»
  simp [binarySegment_aligned, append, «is_binary/1», «is_number/1», «is_tuple/1»,
    Except.bind, Lynx.Except.andAlso_eq, Lynx.Except.orElse_eq, «=:=/2», Term.true, Term.false]

private theorem append_terms (left right : List Term) :
    «++/2» (.list left) (.list right) = .ok (.list (left ++ right)) := by
  induction left with
  | nil => rfl
  | cons first rest ih =>
    change («++/2» (.list rest) (.list right) >>= _) = _
    rw [ih]
    rfl

def tagged (items : List Term) : Term := .tuple #[.atom "array", .list items]

theorem add_concatenates_tagged_arrays (dispatch : Lynx.Dispatcher) (left right : List Term) :
    Elixir.BeamJQ.Operators.«binary/3» dispatch (.atom "add") (tagged left) (tagged right) =
      .ok (.tuple #[.atom "ok", tagged (left ++ right)]) := by
  change («++/2» (.list left) (.list right) >>= _) = _
  rw [append_terms]
  rfl

theorem wrapped_negation_changes_only_the_sign (value : Term.FiniteFloat) :
    Elixir.BeamJQ.Number.«negate/1» (number (.float value)) =
      .ok (number (.float { value with negative := !value.negative })) := by
  simp [number, Elixir.BeamJQ.Number.«negate/1», Elixir.BeamJQ.Number.«double/1».eq_def,
    Elixir.BeamJQ.Number.«opposite/1», «-/1»]

theorem finite_negation_law (value : Term)
    (required : «negation_flips_wrapped_float_sign:requires/1» value = .ok Term.true) :
    «negation_flips_wrapped_float_sign:ensures/1» value = .ok Term.true := by
  obtain ⟨f, rfl⟩ := finite_float value required
  obtain ⟨encoded, segment, _, _, _⟩ := floatSegment_fields { f with negative := !f.negative }
  unfold «negation_flips_wrapped_float_sign:ensures/1»
  change (Elixir.BeamJQ.Number.«negate/1» (number (.float f)) >>= _) = _
  rw [wrapped_negation_changes_only_the_sign, Lynx.Except.ok_bind]
  simp [number, «-/1», segment, «=:=/2»]

end Elixir.BeamJQ.ArithmeticLawsTest
