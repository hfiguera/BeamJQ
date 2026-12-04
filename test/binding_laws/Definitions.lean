module

public import Elixir.BeamJQ.BindingLawsTest
public import Elixir.BeamJQ.Evaluator.Bindings

@[expose] public section

namespace Elixir.BeamJQ.BindingLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Bindings
open Erlang.erlang

def argument (filter caller : Term) : Term := .tuple #[.atom "argument", filter, caller]

theorem binding_arguments_captures_the_caller (params filters : List Term) (functions : List (Term × Term))
    (caller : Term) :
    «bind_arguments/4» (Term.list params) (Term.list filters) (.map functions) caller =
      .ok (.map (((params.zip filters).map fun (slot, filter) => (slot, argument filter caller)).reverse ++ functions)) := by
  induction params generalizing filters functions with
  | nil =>
    unfold «bind_arguments/4»
    rfl
  | cons slot params ih =>
    cases filters with
    | nil =>
      unfold «bind_arguments/4»
      simp
    | cons filter filters =>
      conv => lhs; unfold «bind_arguments/4»
      simpa [Term.list, Erlang.maps.«put/3», List.reverse_cons, List.append_assoc, argument] using
        ih filters ((slot, argument filter caller) :: functions)

theorem definition_scope_uses_definition_fields (id closure caller : Term) (params filters : List Term)
    (functions fields : List (Term × Term)) :
    «definition_scope/6» (.map ((.atom "functions", .map functions) :: fields))
      id closure (Term.list params) (Term.list filters) caller =
      .ok (.map ((.atom "functions", .map
        (((params.zip filters).map fun (slot, filter) => (slot, argument filter caller)).reverse ++
          (id, closure) :: functions)) :: (.atom "functions", .map functions) :: fields)) := by
  unfold «definition_scope/6»
  have found : Term.getMapKeys [.atom "functions"] (.map ((.atom "functions", .map functions) :: fields)) =
      [.map functions] := rfl
  simp [found, Erlang.maps.«put/3», binding_arguments_captures_the_caller, Erlang.maps.«update/3», «is_map/1», Term.true]

theorem definition_scope_law (id slot closure filter caller variables : Term) :
    «definition_keeps_body_variables_and_captures_caller:ensures/6» id slot closure filter caller variables =
      .ok Term.true := by
  unfold «definition_keeps_body_variables_and_captures_caller:ensures/6»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  have called : «definition_scope/6» (.map [(.atom "variables", variables), (.atom "functions", .map [])])
      id closure (Term.list [slot]) (Term.list [filter]) caller =
      .ok (.map [(.atom "functions", .map [(slot, argument filter caller), (id, closure)]),
        (.atom "variables", variables), (.atom "functions", .map [])]) := by
    unfold «definition_scope/6»
    have fields : Term.getMapKeys [.atom "functions"]
        (.map [(.atom "variables", variables), (.atom "functions", .map [])]) = [.map []] := rfl
    simp only [fields, Erlang.maps.«put/3», Lynx.Except.ok_bind]
    rfl
  rw [called, Lynx.Except.ok_bind]
  change Lynx.Except.andAlso
    («=:=/2» (.map [(slot, argument filter caller), (id, closure)]) (.map [(slot, argument filter caller), (id, closure)]))
    («=:=/2» variables variables) = _
  simp [«=:=/2», Lynx.Except.andAlso, Term.true]

theorem pattern_retry_law (item matcher following rest slots next : Term) :
    «pattern_retry_keeps_the_original_item:ensures/6» item matcher following rest slots next =
      .ok Term.true := by
  simp [«pattern_retry_keeps_the_original_item:ensures/6», «pattern_attempt/4», «=:=/2»]

end Elixir.BeamJQ.BindingLawsTest
