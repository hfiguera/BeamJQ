module

public import Elixir.BeamJQ.Verification.C09LawsTest
public import OrderedFlatten

@[expose] public section

namespace Elixir.BeamJQ.Verification.C09LawsTest

open Lynx (Dispatcher Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Flatten
open Elixir.BeamJQ.FlattenLawsTest
open Elixir.BeamJQ.ObjectLawsTest
open Erlang.erlang

theorem object_insertion_order_law (fuel : Nat) (first last : Term) :
    Lynx.apply «flatten_visits_object_values_in_insertion_order:ensures/2» Erlang.program.fun_table
      fuel first last = .ok Term.true := by
  let z := key 122
  let a := key 97
  let b := key 98
  let forest : Forest := .array false (.leaf (.number first) .empty)
    (.array false .empty (.array true (.array false (.leaf (.number last) .empty) .empty) .empty))
  let entries : List (Term × Term) :=
    [(z, Term.list [.tuple #[.atom "number", first]]), (a, Term.nil),
      (b, arrayTerm [Term.list [.tuple #[.atom "number", last]]])]
  let fields := Term.map [(a, Term.nil), (b, arrayTerm [Term.list [.tuple #[.atom "number", last]]]),
    (z, Term.list [.tuple #[.atom "number", first]])]
  have loaded : ∀ entry ∈ entries, «map_get/2» entry.1 fields = .ok entry.2 := by
    intro entry member
    simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl <;> rfl
  have observed := flatten_ordered_forest fuel fields entries forest rfl loaded
  unfold Lynx.apply «flatten_visits_object_values_in_insertion_order:ensures/2»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («run/2» (flattenDispatch fuel) (orderedObject fields (entries.map Prod.fst).reverse)
    unbounded >>= _) = _
  rw [observed, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

end Elixir.BeamJQ.Verification.C09LawsTest
