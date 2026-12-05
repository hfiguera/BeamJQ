module

public import Elixir.BeamJQ.PatternLawsTest
public import Elixir.BeamJQ.Pattern
public import Lynx.Modules.Erlang.maps

@[expose] public section

namespace Elixir.BeamJQ.PatternLawsTest

open Lynx (Term)
open Erlang.erlang Elixir.BeamJQ.Pattern

theorem capture_lookup_law (captured name : Term)
    (map : «capture_projects_the_requested_binding:requires/2» captured name = .ok Term.true) :
    «capture_projects_the_requested_binding:ensures/2» captured name = .ok Term.true := by
  cases captured <;> simp [«capture_projects_the_requested_binding:requires/2», «is_map/1»,
    Term.true, Term.false] at map
  case map entries =>
    unfold «capture_projects_the_requested_binding:ensures/2» «capture/2» Erlang.maps.«find/2»
    have keys : Term.getMapKeys [name] (.map entries) =
        ((Term.mapLookup entries name).map fun slot => [slot]).getD [] := by
      change ([name].mapM (Term.mapLookup entries)).getD [] = _
      cases found : Term.mapLookup entries name <;> simp [found]
    cases found : Term.mapLookup entries name <;> simp [keys, found, «=:=/2»]

end Elixir.BeamJQ.PatternLawsTest
