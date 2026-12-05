module

public import Coefficients

@[expose] public section

namespace Elixir.BeamJQ.DecimalComparisonLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Decimal Erlang.erlang

private theorem drop_all_zeros (bytes : List UInt8) :
    bytes.dropWhile (· == 48) = [] ↔ ∀ digit ∈ bytes, digit = 48 := by
  induction bytes with
  | nil => simp
  | cons digit rest ih =>
    by_cases zero : digit = 48
    · subst digit
      simp [ih]
    · have different : (digit == (48 : UInt8)) = false := by simpa using zero
      simp [different, zero]

theorem trimming_is_empty_exactly_for_zeros (bytes : List UInt8) :
    trimmedBytes bytes = [] ↔ ∀ digit ∈ bytes, digit = 48 := by
  simpa [trimmedBytes] using drop_all_zeros bytes.reverse

private theorem compares_coefficient_to_empty (digits : List UInt8) :
    «/=/2» (coefficient digits) (coefficient []) =
      .ok (if digits = [] then Term.false else Term.true) := by
  have same : Term.compare ((coefficient digits).fuel (coefficient []))
      (coefficient digits) (coefficient []) = .eq ↔ digits = [] := by
    unfold coefficient
    rw [Term.binary_compare_eq]
    simp
  simp only [«/=/2», Term.equal_eq_decide, decide_eq_true_eq, same]

private theorem trimmed_empty (digits : List UInt8) :
    trimmedBytes digits = [] ↔ digits.any (· != 48) = false := by
  rw [trimming_is_empty_exactly_for_zeros, List.any_eq_false]
  simp

def roundsUp (kept next : Int) (digits : List UInt8) : Prop :=
  next > 53 ∨ (next = 53 ∧ (kept.tmod 2 ≠ 0 ∨ digits.any (· != 48)))

instance (kept next : Int) (digits : List UInt8) : Decidable (roundsUp kept next digits) :=
  inferInstanceAs (Decidable (next > 53 ∨ (next = 53 ∧ (kept.tmod 2 ≠ 0 ∨ digits.any (· != 48) = true))))

private theorem round_up_in_half_case (kept : Int) (digits : List UInt8) :
    «round_up?/3» (.integer kept) (.integer 53) (coefficient digits) =
      .ok (if kept.tmod 2 ≠ 0 ∨ digits.any (· != 48) then Term.true else Term.false) := by
  unfold «round_up?/3»
  change («rem/2» (.integer kept) (.integer 2) >>= _) = _
  rw [«rem/2_integers» _ _ (by decide), Lynx.Except.ok_bind]
  by_cases even : kept.tmod 2 = 0
  · simp only [«/=/2_integers», even, ite_true, Term.false, Lynx.Except.orElse_false]
    change («trim_coefficient_zeros/1» (coefficient digits) >>= _) = _
    rw [trims_only_trailing_zero_bytes, Lynx.Except.ok_bind]
    change «/=/2» (coefficient (trimmedBytes digits)) (coefficient []) = _
    rw [compares_coefficient_to_empty]
    cases nonzero : digits.any (· != 48)
    · simp [(trimmed_empty digits).mpr nonzero]
    · have nonempty : trimmedBytes digits ≠ [] := by
        intro empty
        have falsy := (trimmed_empty digits).mp empty
        simp [nonzero] at falsy
      simp [nonempty]
  · simp [«/=/2_integers», even, Term.true]

private theorem round_up_matches_half_even (kept next : Int) (digits : List UInt8) :
    «round_up?/3» (.integer kept) (.integer next) (coefficient digits) =
      .ok (if roundsUp kept next digits then Term.true else Term.false) := by
  by_cases big : 53 < next
  · unfold «round_up?/3»
    simp [«>/2_integers», big, Term.true, roundsUp]
  · by_cases half : next = 53
    · subst next
      simpa [roundsUp] using round_up_in_half_case kept digits
    · unfold «round_up?/3»
      simp only [«>/2_integers», big, ite_false, Lynx.Except.guard_ok, Term.false]
      have noRound : ¬roundsUp kept next digits := fun decision => decision.elim big (fun h => half h.1)
      rw [ite_eq_right noRound]
      change (match Term.integer next with
        | .integer 53 => _
        | _ => (Except.ok Term.false : Except Lynx.Exception Term)) = _
      split
      · rename_i equality
        exact (half (Term.integer.inj equality)).elim
      · rfl

theorem arithmetic_coefficient_rounds_half_even (kept next : Int) (digits : List UInt8) :
    «round_arithmetic_coefficient/3» (.integer kept) (.integer next) (coefficient digits) =
      .ok (.integer (if roundsUp kept next digits then kept + 1 else kept)) := by
  unfold «round_arithmetic_coefficient/3»
  rw [round_up_matches_half_even, Lynx.Except.ok_bind]
  by_cases rounds : roundsUp kept next digits <;> simp [rounds, Term.true, Term.false, Term.isMember_cons]

theorem half_even_rounding_law :
    «arithmetic_coefficient_uses_half_even_rounding:ensures/0» = .ok Term.true := by
  unfold «arithmetic_coefficient_uses_half_even_rounding:ensures/0»
  change (do
    let a ← «round_arithmetic_coefficient/3» (.integer 24) (.integer 52) (coefficient [57, 57])
    let b ← «round_arithmetic_coefficient/3» (.integer 24) (.integer 53) (coefficient [48, 48, 48])
    let c ← «round_arithmetic_coefficient/3» (.integer 25) (.integer 53) (coefficient [48, 48, 48])
    let d ← «round_arithmetic_coefficient/3» (.integer 24) (.integer 53) (coefficient [48, 48, 49])
    let e ← «round_arithmetic_coefficient/3» (.integer 24) (.integer 54) (coefficient [48, 48, 48])
    «=:=/2» (.tuple #[a, b, c, d, e])
      (.tuple #[.integer 24, .integer 24, .integer 26, .integer 25, .integer 25])) = _
  simp only [arithmetic_coefficient_rounds_half_even, Lynx.Except.ok_bind]
  simp [roundsUp, «=:=/2»]

end Elixir.BeamJQ.DecimalComparisonLawsTest
