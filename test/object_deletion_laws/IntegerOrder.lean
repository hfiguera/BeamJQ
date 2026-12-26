module

public import Elixir.BeamJQ.Number

@[expose] public section

namespace Elixir.BeamJQ.ObjectDeletionLawsTest

open Lynx (Term)
open Erlang.erlang

def orderTerm (o : Ordering) : Term :=
  match o with
  | .lt => .atom "lt"
  | .eq => .atom "eq"
  | .gt => .atom "gt"

theorem number_order (a b : Int) :
    Elixir.BeamJQ.Number.«compare/2» (.integer a) (.integer b) = .ok (orderTerm (compare a b)) := by
  unfold Elixir.BeamJQ.Number.«compare/2»
  simp [«is_integer/1», Term.true]
  unfold Elixir.BeamJQ.Number.«order/2»
  have ltEq : «</2» (.integer a) (.integer b) = .ok (if a < b then Term.true else Term.false) :=
    «</2_integers» _ _
  by_cases equal : a = b
  · subst b
    simp [orderTerm]
  · by_cases lower : a < b
    · simp [«==/2_integers», equal, ltEq, lower, Term.false, Term.true, orderTerm, Int.compare_eq_lt.mpr lower]
    · have greater : b < a := by omega
      simp [«==/2_integers», equal, ltEq, lower, Term.false, orderTerm, Int.compare_eq_gt.mpr greater]

end Elixir.BeamJQ.ObjectDeletionLawsTest
