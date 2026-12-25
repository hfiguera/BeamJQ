module

public import Elixir.BeamJQ.Evaluator.Bindings

@[expose] public section

namespace Elixir.BeamJQ.BindingLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Bindings
open Erlang.erlang

def binding (value origin : Term) : Term := .tuple #[value, origin]

theorem stored_binding (entries : List (Term × Term)) (slot value origin : Term) :
    «store/4» (.map entries) slot value origin =
      .ok (.map (Term.mapPut slot (binding value origin) entries)) := by
  rfl

theorem fetch_present (entries : List (Term × Term)) (slot value : Term)
    (present : Term.mapLookup entries slot = some value) :
    «fetch/2» (.map entries) slot = .ok value := by
  simp [«fetch/2», «map_get/2», present]

theorem reads_bound_value (entries : List (Term × Term)) (slot value origin : Term) :
    («store/4» (.map entries) slot value origin >>= («fetch/2» · slot)) = .ok (binding value origin) := by
  rw [stored_binding, Lynx.Except.ok_bind]
  apply fetch_present
  simp

end Elixir.BeamJQ.BindingLawsTest
