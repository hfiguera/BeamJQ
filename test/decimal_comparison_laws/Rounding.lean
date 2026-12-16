module

public import DecimalRounding
public import Elixir.BeamJQ.DecimalComparisonLawsTest

@[expose] public section

namespace Elixir.BeamJQ.DecimalComparisonLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Decimal Erlang.erlang

theorem half_even_rounding_law (kept : Term)
    (valid : «arithmetic_coefficient_uses_half_even_rounding:requires/1» kept = .ok Term.true) :
    «arithmetic_coefficient_uses_half_even_rounding:ensures/1» kept = .ok Term.true := by
  cases kept <;> simp [«arithmetic_coefficient_uses_half_even_rounding:requires/1»,
    «is_integer/1», Term.true, Term.false] at valid
  rename_i n
  unfold «arithmetic_coefficient_uses_half_even_rounding:ensures/1»
  have round (next : Int) (rest : List UInt8) := arithmetic_coefficient_rounds_half_even n next rest
  have even : n.tmod 2 = 0 ∨ n.tmod 2 = 1 := by
    rw [Int.tmod_eq_emod_of_nonneg valid]
    omega
  simp [coefficient] at round
  rcases even with h | h <;>
    simp [round 52 [57,57], round 53 [48,48,48], round 53 [48,48,49], round 54 [48,48,48],
      «rem/2», h, roundsUp, «=:=/2»]

end Elixir.BeamJQ.DecimalComparisonLawsTest
