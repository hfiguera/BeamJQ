module

public import Elixir.BeamJQ.Ordering
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.DirectOrderLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Ordering

private def directPredicate : Term := .function false "Elixir.BeamJQ.Ordering" "direct_key?" 1 #[]
abbrev dispatch (depth : Nat) := Lynx.Dispatcher.ofTable Erlang.program.fun_table depth

theorem direct_keys (depth : Nat) (xs : List Term)
    (ok : ∀ x ∈ xs, «direct_key?/1» x = .ok Term.true) :
    «direct_keys?/1» (dispatch depth) (.list xs) = .ok Term.true := by
  have walk : Erlang.lists.«all_1/2» (dispatch depth) directPredicate (.list xs) = .ok Term.true := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have accepted := ok x (by simp)
      rw [Term.list, Erlang.lists.«all_1/2», directPredicate, dispatch,
        Erlang.program.«Elixir.BeamJQ.Ordering:direct_key?/1».pure]
      change («direct_key?/1» x >>= _) = _
      rw [accepted, Lynx.Except.ok_bind]
      exact ih (fun t ht => ok t (by simp [ht]))
  cases xs <;> exact walk

def input (tagged : Bool) (items : List Term) : Term :=
  if tagged then .tuple #[.atom "array", .list items] else .list items

-- Specify the domain independently of the optimizer's predicate.
inductive Direct : Term → Prop
  | integer (n : Int) : Direct (.integer n)
  | binary (bytes : ByteArray) : Direct (.bitstring bytes 0 (Term.Bitstring.valid_aligned _))

end Elixir.BeamJQ.DirectOrderLawsTest
