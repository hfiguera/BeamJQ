module

public import Result
public import StoredBinding

@[expose] public section

namespace Elixir.BeamJQ.ContainmentLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Containment Elixir.BeamJQ.Evaluator.Bindings
open Elixir.BeamJQ.BindingLawsTest (binding stored_binding fetch_present)

variable {family : Family}

-- One container result of the lowered bind/pipe. The slot may shadow
-- an existing variable, and the pattern can have any binding origin.
theorem inside_reverses_operands (fuel : Nat) (pattern container : Term) (variables : Fields)
    (slot origin : Term) :
    «inside_result/5» (dispatch fuel) pattern container (.map variables) slot origin =
      «check/2» (dispatch fuel) container pattern := by
  let scope := Term.mapPut slot (binding pattern origin) variables
  have read : «fetch/2» (.map scope) slot = .ok (binding pattern origin) :=
    fetch_present scope slot _ (by simp [scope])
  simp only [«inside_result/5», Elixir.BeamJQ.Resolver.«inside_filter/2», Lynx.Except.pure_eq_ok,
    Lynx.Except.ok_bind, stored_binding, scope] at read ⊢
  rw [read, Lynx.Except.ok_bind]
  rfl

theorem inside (fuel : Nat) (enough : 10000 < fuel) (pattern container : Term) (variables : Fields)
    (slot origin : Term) (input : Supported family pattern) (output : Supported family container)
    (same : (readNode container).kind = (readNode pattern).kind) :
    «inside_result/5» (dispatch fuel) pattern container (.map variables) slot origin =
      .ok (result (matchesAt 10001 container pattern)) := by
  rw [inside_reverses_operands]
  exact contains fuel enough container pattern output input same

end Elixir.BeamJQ.ContainmentLawsTest
