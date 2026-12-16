module

public import Elixir.BeamJQ.Verification.V15LawsTest
public import Elixir.BeamJQ.Numeric

@[expose] public section

namespace Elixir.BeamJQ.Verification.V15LawsTest

open Lynx (Term)
open Erlang.erlang Elixir.BeamJQ.Numeric

-- Each intermediate operation rounds to binary64 before the next one.
theorem hypot_factor_rounded (ratio square sum root : Term.FiniteFloat)
    (squared : ratio.mul ratio = some square)
    (added : Term.FiniteFloat.add ⟨false, 1023, 0⟩ square = some sum)
    (rooted : sum.sqrt = some root) :
    «hypot_factor/1» (.float ratio) = .ok (.float root) := by
  simp only [«hypot_factor/1», «*/2», squared, Option.elim, Lynx.Except.ok_bind, «+/2_floats»,
    added, Erlang.math.sqrt_float, rooted]

theorem hypot_factor_exact (ratio square sum expected : Term.FiniteFloat)
    (squared : ratio.mul ratio = some square)
    (added : Term.FiniteFloat.add ⟨false, 1023, 0⟩ square = some sum)
    (nonnegative : 0 ≤ expected.toRat) (perfect : sum.toRat = expected.toRat * expected.toRat) :
    ∃ result : Term.FiniteFloat, «hypot_factor/1» (.float ratio) = .ok (.float result) ∧
      result.toRat = expected.toRat := by
  cases root : sum.sqrt with
  | none =>
    have negative := (Term.FiniteFloat.sqrt_eq_none sum).mp root
    exact (Rat.not_lt.mpr (by rw [perfect]; exact Rat.mul_nonneg nonnegative nonnegative) negative).elim
  | some result =>
    exact ⟨result, hypot_factor_rounded ratio square sum result squared added root,
      Term.FiniteFloat.sqrt_exact root expected nonnegative perfect⟩

theorem hypot_factor_defined (ratio : Term)
    (requires : «hypot_factor_returns_a_float:requires/1» ratio = .ok Term.true) :
    «hypot_factor_returns_a_float:ensures/1» ratio = .ok Term.true := by
  cases ratio <;> simp [«hypot_factor_returns_a_float:requires/1», «is_float/1»,
    Term.true, Term.false] at requires
  rename_i value
  cases squared : value.mul value with
  | none => simp [«*/2», squared] at requires
  | some square =>
    cases added : Term.FiniteFloat.add ⟨false, 1023, 0⟩ square with
    | none => simp [«*/2», squared, added] at requires
    | some sum =>
      simp [«*/2», squared, added, «>=/2», Term.compare_floats, compareOfLessAndEq] at requires
      cases root : sum.sqrt with
      | none =>
        have negative := (Term.FiniteFloat.sqrt_eq_none sum).mp root
        simp [negative] at requires
      | some result =>
        rw [«hypot_factor_returns_a_float:ensures/1»,
          hypot_factor_rounded value square sum result squared added root]
        rfl

end Elixir.BeamJQ.Verification.V15LawsTest
