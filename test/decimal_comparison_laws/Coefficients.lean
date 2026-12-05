module

public import Elixir.BeamJQ.DecimalComparisonLawsTest
public import DecimalOrdering

@[expose] public section

namespace Elixir.BeamJQ.DecimalComparisonLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Decimal
open Erlang.erlang

theorem normalized_order_law (left right : Term) :
    «normalized_decimal_order_ignores_the_cache:ensures/2» left right = .ok Term.true := by
  change (do
    let a ← «compare/2» (cachedDecimal [49, 50, 48, 48] (-2) false left)
      (cachedDecimal [49, 50] 0 false right)
    let b ← «compare/2» (cachedDecimal [50, 48] 0 true left)
      (cachedDecimal [49, 57, 48] (-1) true right)
    let c ← «compare/2» (cachedDecimal [57, 57] (-1) false left)
      (cachedDecimal [49] 1 false right)
    let d ← «compare/2» (cachedDecimal [48] (-3) true left) (cachedDecimal [48] 10 false right)
    «=:=/2» (.tuple #[a, b, c, d]) (.tuple #[.atom "eq", .atom "lt", .atom "lt", .atom "eq"])) = _
  simp only [compare_stored_coefficients]
  rfl

end Elixir.BeamJQ.DecimalComparisonLawsTest
