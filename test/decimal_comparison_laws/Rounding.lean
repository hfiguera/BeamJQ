module

public import DecimalRounding
public import Elixir.BeamJQ.DecimalComparisonLawsTest

@[expose] public section

namespace Elixir.BeamJQ.DecimalComparisonLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Decimal Erlang.erlang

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
