module

public import Elixir.BeamJQ.ArraySearchLawsTest
public import Elixir.BeamJQ.Ordering

@[expose] public section

namespace Elixir.BeamJQ.ArraySearchLawsTest

open Lynx (Term)
open Erlang.erlang Elixir.BeamJQ.Ordering

theorem boolean_target (target : Term) (typed : «is_boolean/1» target = .ok Term.true) :
    target = Term.true ∨ target = Term.false := by
  cases target <;> simp [«is_boolean/1», Term.true, Term.false] at typed
  case atom name =>
    by_cases yes : name = "true" <;> by_cases no : name = "false" <;>
      simp_all [Term.true, Term.false]

theorem tagged_search (dispatch : Lynx.Dispatcher) (items : List Term) (target : Term) :
    «search/2» dispatch (.tuple #[.atom "array", .list items]) target =
      «search/2» dispatch (.list items) target := by
  rw [«search/2»]

theorem list_search_uses_tuple (dispatch : Lynx.Dispatcher) (items : List Term) (target index : Term)
    (fits : items.length < 2 ^ 24)
    (searched : Elixir.BeamJQ.Evaluator.ArraySearch.«search/3» dispatch (.tuple items.toArray) target
        (.function true "Elixir.BeamJQ.Comparison" "compare_bounded" 2 #[]) =
      .ok (.tuple #[.atom "ok", index])) :
    «search/2» dispatch (Term.list items) target = .ok (.tuple #[.atom "ok", index]) := by
  have converted : «list_to_tuple/1» (Term.list items) = .ok (.tuple items.toArray) := by
    simp [«list_to_tuple/1», fits]
  cases items <;> rw [«search/2»] <;>
    simp [Term.list, «is_list/1», converted, searched, Term.true] at *

end Elixir.BeamJQ.ArraySearchLawsTest
