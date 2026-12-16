module

public import Elixir.BeamJQ.NumericPredicateLawsTest
public import Elixir.BeamJQ.Numeric

@[expose] public section

namespace Elixir.BeamJQ.NumericPredicateLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Numeric
open Elixir.BeamJQ.Number
open Erlang.erlang

def smallestNormal : Term.FiniteFloat := ⟨false, 1, 0⟩

private theorem two_pow_at_least_one (n : Nat) : (1 : Rat) ≤ (2 : Rat)^n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ]
    exact Rat.le_trans ih (by
      conv => lhs; rw [← Rat.mul_one ((2 : Rat)^n)]
      exact Rat.mul_le_mul_of_nonneg_left (by decide) (Rat.pow_nonneg (by decide)))

theorem normal_threshold_matches_exponent (value : Term.FiniteFloat) :
    smallestNormal.toRat ≤ value.magnitude ↔ value.exponent.val ≠ 0 := by
  let unit := (2 : Rat)^(-1074 : Int)
  have unitPos : 0 < unit := Rat.zpow_pos (by decide)
  have threshold : smallestNormal.toRat = ((2 ^ 52 : Nat) : Rat) * unit := rfl
  rw [threshold]
  by_cases subnormal : value.exponent.val = 0
  · have magnitude : value.magnitude = (value.fraction.val : Rat) * unit := by
      simp only [Term.FiniteFloat.magnitude, ite_eq_left subnormal]
      by_cases zero : value.fraction.val = 0
      · rw [ite_eq_left zero, zero]
        change (0 : Rat) = 0 * unit
        rw [Rat.zero_mul]
      · rw [ite_eq_right zero]
    rw [magnitude]
    have smaller : (value.fraction.val : Rat) < ((2 ^ 52 : Nat) : Rat) :=
      Rat.natCast_lt_natCast.mpr value.fraction.isLt
    refine ⟨fun tooLarge => ?_, fun notZero => (notZero subnormal).elim⟩
    exact (Rat.not_le.mpr (Rat.mul_lt_mul_of_pos_right smaller unitPos) tooLarge).elim
  · let distance := value.exponent.val - 1
    have exponent : Int.ofNat value.exponent.val - 1075 = -1074 + (distance : Int) := by
      dsimp [distance]
      omega
    have coefficient : ((2 ^ 52 : Nat) : Rat) ≤ ((2 ^ 52 + value.fraction.val : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _)
    refine ⟨fun _ => subnormal, fun _ => ?_⟩
    simp only [Term.FiniteFloat.magnitude, ite_eq_right subnormal]
    rw [exponent, Rat.zpow_add (by decide), Rat.zpow_natCast, ← Rat.mul_assoc]
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right coefficient (Rat.le_of_lt unitPos))
    conv => lhs; rw [← Rat.mul_one (((2 ^ 52 + value.fraction.val : Nat) : Rat) * unit)]
    exact Rat.mul_le_mul_of_nonneg_left (two_pow_at_least_one distance)
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt unitPos))

def normalFlag (value : Term.FiniteFloat) : Term :=
  if value.exponent.val = 0 then Term.false else Term.true

theorem finite_isnormal_matches_exponent (value : Term.FiniteFloat) :
    «predicate/2» (.atom "normal") (.tuple #[.atom "number", .float value]) = .ok (normalFlag value) := by
  let magnitude : Term.FiniteFloat := {value with negative := false}
  change («double/1» (.tuple #[.atom "number", .float value]) >>= _) = _
  simp only [«double/1»]
  change «>=/2» (.float magnitude) (.float smallestNormal) = _
  have comparison : Term.compare ((Term.float magnitude).fuel (.float smallestNormal))
      (.float magnitude) (.float smallestNormal) = compareOfLessAndEq value.magnitude smallestNormal.toRat := by
    rw [Term.compare_floats]
    rfl
  have threshold := normal_threshold_matches_exponent value
  by_cases below : value.magnitude < smallestNormal.toRat
  · have exponent : value.exponent.val = 0 := by
      exact Decidable.byContradiction fun notZero => Rat.not_le.mpr below (threshold.mpr notZero)
    simp [«>=/2», comparison, compareOfLessAndEq, below, normalFlag, exponent, Term.false]
  · have exponent := threshold.mp (Rat.not_lt.mp below)
    by_cases equal : value.magnitude = smallestNormal.toRat <;>
      simp [«>=/2», comparison, compareOfLessAndEq, below, equal, normalFlag, exponent, Term.true]

private theorem exponent_bits (value : Term.FiniteFloat) :
    «nonzero_exponent?/1» (.float value) = .ok (normalFlag value) := by
  obtain ⟨_, segment, sign, exponent, fraction⟩ := floatSegment_fields value
  unfold «nonzero_exponent?/1»
  change (floatSegment (.float value) 64 false >>= _) = _
  rw [segment, Lynx.Except.ok_bind]
  simp only [sign, extract_some, exponent, fraction, matchEnd_bits]
  simp [«/=/2», normalFlag, Term.true, Term.false]

theorem finite_classification_law (value : Term)
    (requires : «finite_classification_matches_binary64_fields:requires/1» value = .ok Term.true) :
    «finite_classification_matches_binary64_fields:ensures/1» value = .ok Term.true := by
  cases value <;> simp [«finite_classification_matches_binary64_fields:requires/1», «is_float/1»,
    Term.true, Term.false] at requires
  unfold «finite_classification_matches_binary64_fields:ensures/1»
  rw [finite_isnormal_matches_exponent, Lynx.Except.ok_bind, exponent_bits, Lynx.Except.ok_bind]
  simp [«predicate/2», «double/1», «is_number/1», «is_tuple/1», «tuple_size/1»,
    «element/2», «==/2», «=:=/2», Term.true, Term.false]

theorem special_classifications_law (special : Term)
    (valid : special = .atom "nan" ∨ special = .atom "negative_infinity" ∨ special = .atom "positive_infinity") :
    «special_classifications_are_disjoint:ensures/1» special = .ok Term.true := by
  rcases valid with rfl | rfl | rfl <;>
    simp [«special_classifications_are_disjoint:ensures/1», «classifications/1», «predicate/2»,
      «double/1», «is_number/1», «is_tuple/1», «tuple_size/1», «element/2», «==/2»,
      «/=/2», «=:=/2», Term.true, Term.false]

end Elixir.BeamJQ.NumericPredicateLawsTest
