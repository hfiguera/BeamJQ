module

public import Elixir.BeamJQ.Number

@[expose] public section

namespace Elixir.BeamJQ.IntegerComparison

open Lynx (Term)
open Erlang.erlang

def integerOrder (a b : Int) : Term :=
  .atom (if a < b then "lt" else if a > b then "gt" else "eq")

theorem compare_integers (a b : Int) :
    Elixir.BeamJQ.Number.«compare/2» (.integer a) (.integer b) = .ok (integerOrder a b) := by
  unfold Elixir.BeamJQ.Number.«compare/2»
  simp [«is_integer/1», Term.true]
  unfold Elixir.BeamJQ.Number.«order/2»
  by_cases lower : a < b
  · have apart : a ≠ b := by omega
    simp [«==/2_integers», apart, «</2_integers», lower, integerOrder, Term.true, Term.false]
  · by_cases greater : a > b
    · have apart : a ≠ b := by omega
      simp [«==/2_integers», apart, «</2_integers», lower, greater, integerOrder, Term.false]
    · have same : a = b := by omega
      subst b
      simp [integerOrder]

end Elixir.BeamJQ.IntegerComparison
