module

public import Elixir.BeamJQ.BesselLawsTest
public import Elixir.BeamJQ.Bessel

@[expose] public section

namespace Elixir.BeamJQ.BesselLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Bessel Erlang.erlang

theorem zero_endpoints_law (order : Term)
    (integer : «zero_endpoints_for_integer_orders:requires/1» order = .ok Term.true) :
    «zero_endpoints_for_integer_orders:ensures/1» order = .ok Term.true := by
  cases order <;> simp [«zero_endpoints_for_integer_orders:requires/1», «is_integer/1»,
    Term.true, Term.false] at integer
  case integer order =>
    by_cases zero : order = 0
    · subst order; rfl
    · simp [«zero_endpoints_for_integer_orders:ensures/1», «jn/2», «yn/2», «==/2», «=:=/2»,
        zero, Term.true, Term.false]

end Elixir.BeamJQ.BesselLawsTest
