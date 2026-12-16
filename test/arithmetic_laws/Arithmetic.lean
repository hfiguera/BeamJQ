module

public import Elixir.BeamJQ.ArithmeticLawsTest
public import Elixir.BeamJQ.Number
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.ArithmeticLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Number
open Erlang.erlang

def number (value : Term) : Term := .tuple #[.atom "number", value]
def numericResult (value : Term) : Term := .tuple #[.atom "ok", number value]
def zeroDivisor : Term := .tuple #[.atom "error", .atom "zero_divisor"]

theorem infinity_arithmetic_law (sign : Term)
    (valid : sign = .atom "positive_infinity" ∨ sign = .atom "negative_infinity") :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «infinity_arithmetic:ensures/1» Erlang.program.fun_table depth sign = .ok Term.true := by
  refine ⟨0, ?_⟩
  intro depth _
  rcases valid with rfl | rfl <;> {
    unfold «infinity_arithmetic:ensures/1» «binary/3»
    simp only [Lynx.apply_eq, «double/1»]
    delta «calculate/3»
    have negativeTwo : «negative?/1» (.float ⟨true, 1024, 0⟩) = .ok Term.true := by
      unfold «negative?/1»
      rfl
    have nonzero : (Term.FiniteFloat.mk true 1024 0).toRat ≠ 0 := by decide +kernel
    let positive := Term.atom "positive_infinity"
    let negative := Term.atom "negative_infinity"
    let zero := Term.float ⟨false, 0, 0⟩
    have positiveNonzero : Term.compare (positive.fuel zero) positive zero ≠ .eq := by decide +kernel
    have negativeNonzero : Term.compare (negative.fuel zero) negative zero ≠ .eq := by decide +kernel
    dsimp [positive, negative, zero] at positiveNonzero negativeNonzero
    simp [«add/2», «opposite/1», «signed_infinity/2», negativeTwo, «==/2», «/=/2»,
      «=:=/2», Term.true, Term.false, nonzero, positiveNonzero, negativeNonzero]
    simp [«negative?/1», «is_number/1», Term.false] <;> rfl
  }

theorem finite_float (value : Term) (isFloat : «is_float/1» value = .ok Term.true) :
    ∃ f : Term.FiniteFloat, value = .float f := by
  cases value <;> simp [«is_float/1», Term.true, Term.false] at isFloat
  exact ⟨_, rfl⟩

theorem dividing_by_either_zero_law (value : Term)
    (required : «dividing_by_either_zero:requires/1» value = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «dividing_by_either_zero:ensures/1» Erlang.program.fun_table depth value = .ok Term.true := by
  obtain ⟨_, rfl⟩ := finite_float value required
  refine ⟨0, ?_⟩
  intro depth _
  unfold «dividing_by_either_zero:ensures/1» «binary/3»
  simp only [Lynx.apply_eq, «double/1»]
  delta «calculate/3»
  rfl

def truncated (value : Term.FiniteFloat) : Int := value.toRat.num.tdiv value.toRat.den

def int64 (value : Term.FiniteFloat) : Int :=
  min (max (truncated value) (-9223372036854775808)) 9223372036854775807

private theorem max_integer (left right : Int) :
    «max/2» (.integer left) (.integer right) = .ok (.integer (max left right)) := by
  by_cases order : right ≤ left
  · simp [«max/2», Int.isGE_compare, order, Int.max_eq_left order]
  · simp [«max/2», Int.isGE_compare, order, Int.max_eq_right (Int.le_of_not_le order)]

private theorem min_integer (left right : Int) :
    «min/2» (.integer left) (.integer right) = .ok (.integer (min left right)) := by
  simp [«min/2», Int.isLE_compare, Int.min_def]
  split <;> rfl

theorem truncates_and_saturates_to_int64 (value : Term.FiniteFloat) :
    «truncate_int64/1» (.float value) = .ok (.integer (int64 value)) := by
  simp [«truncate_int64/1», «trunc/1», int64, truncated]

def int64Remainder (left right : Int) : Except Lynx.Exception Term :=
  if right = 0 then .ok zeroDivisor
  else numericResult <$> «float/1» (.integer (left.tmod right))

theorem finite_remainder_uses_int64 (dispatch : Dispatcher) (left right : Term.FiniteFloat) :
    «binary/3» dispatch (.atom "remainder") (number (.float left)) (number (.float right)) =
      int64Remainder (int64 left) (int64 right) := by
  unfold «binary/3»
  simp only [number, «double/1»]
  delta «calculate/3»
  change ((«truncate_int64/1» (.float right) >>= fun divisor =>
      match divisor with
        | .integer 0 => pure (Term.atom "zero_divisor")
        | other => do
          let dividend ← «truncate_int64/1» (.float left)
          let remainder ← «rem/2» dividend other
          «float/1» remainder) >>= fun result =>
      match result with
      | .atom "zero_divisor" => pure zeroDivisor
      | other => pure (numericResult other)) = _
  rw [truncates_and_saturates_to_int64, Lynx.Except.ok_bind]
  by_cases divisor : int64 right = 0
  · simp [int64Remainder, divisor]
  · have step : ∀ n : Int, n ≠ 0 → (match Term.integer n with
      | .integer 0 => pure (Term.atom "zero_divisor")
      | other => do
        let dividend ← «truncate_int64/1» (.float left)
        let result ← «rem/2» dividend other
        «float/1» result) = «float/1» (.integer ((int64 left).tmod n)) := by
      intro n nonzero
      split
      · rename_i equal
        exact (nonzero (Term.integer.inj equal)).elim
      · simp [truncates_and_saturates_to_int64, «rem/2_integers», nonzero]
    rw [step _ divisor]
    unfold int64Remainder
    rw [ite_eq_right divisor]
    let converted : Except Lynx.Exception Term := match Term.FiniteFloat.ofInt ((int64 left).tmod (int64 right)) with
      | some f => Except.ok (Term.float f)
      | none => Except.error (Lynx.Exception.error (.atom "badarg"))
    change (converted >>= _) = numericResult <$> converted
    unfold converted
    cases Term.FiniteFloat.ofInt ((int64 left).tmod (int64 right)) <;> rfl

theorem remainder_rejects_truncated_zero_law (left right : Term)
    (required : «remainder_rejects_truncated_zero:requires/2» left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «remainder_rejects_truncated_zero:ensures/2» Erlang.program.fun_table depth left right =
        .ok Term.true := by
  simp only [«remainder_rejects_truncated_zero:requires/2», Term.true, Lynx.Except.andAlso_eq_true] at required
  obtain ⟨⟨leftFloat, rightFloat⟩, zero⟩ := required
  obtain ⟨a, rfl⟩ := finite_float left leftFloat
  obtain ⟨b, rfl⟩ := finite_float right rightFloat
  have zeroTrunc : truncated b = 0 := by
    change («==/2» (.integer (truncated b)) (.integer 0)) = .ok Term.true at zero
    by_cases equal : truncated b = 0
    · exact equal
    · simp [«==/2_integers», equal, Term.true, Term.false] at zero
  refine ⟨0, ?_⟩
  intro depth _
  unfold «remainder_rejects_truncated_zero:ensures/2»
  rw [Lynx.apply_eq]
  change («binary/3» _ (.atom "remainder") (number (.float a)) (number (.float b)) >>= _) = _
  rw [finite_remainder_uses_int64]
  have int64Zero : int64 b = 0 := by rw [int64, zeroTrunc]; rfl
  simp [int64Remainder, int64Zero, zeroDivisor, «=:=/2»]

theorem remainder_with_nonfinite_values_law (sign : Term)
    (valid : sign = .atom "positive_infinity" ∨ sign = .atom "negative_infinity") :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «remainder_with_nonfinite_values:ensures/1» Erlang.program.fun_table depth sign = .ok Term.true := by
  refine ⟨0, ?_⟩
  intro depth _
  rcases valid with rfl | rfl <;> {
    unfold «remainder_with_nonfinite_values:ensures/1» «binary/3»
    simp only [Lynx.apply_eq, «double/1»]
    delta «calculate/3»
    have three : int64 ⟨false, 1024, 2251799813685248⟩ = 3 := by decide +kernel
    have five : int64 ⟨false, 1025, 1125899906842624⟩ = 5 := by decide +kernel
    have positive : «truncate_int64/1» (.atom "positive_infinity") = .ok (.integer 9223372036854775807) := rfl
    have negative : «truncate_int64/1» (.atom "negative_infinity") = .ok (.integer (-9223372036854775808)) := rfl
    simp [truncates_and_saturates_to_int64, three, five, positive, negative, «rem/2», «=:=/2»] <;> rfl
  }

end Elixir.BeamJQ.ArithmeticLawsTest
