module

public import Elixir.BeamJQ.ArrayDifference

@[expose] public section

namespace Elixir.BeamJQ.ArrayDifferenceLawsTest

open Lynx (Term)
open Elixir.BeamJQ.ArrayDifference

def excluded (right : List Term) (key : Term) : Bool :=
  right.any (fun z => Term.equalExact (key.fuel z) key z)

def index (right : List Term) := Term.mapPutAll [] (right.map (·, Term.true))

theorem membership (right : List Term) (key : Term) :
    (Term.mapLookup (index right) key).isSome = excluded right key := by
  apply Bool.eq_iff_iff.mpr
  simp [excluded, index, Term.mapLookup_mapPutAll, Term.mapLookup_nil, Term.mapLookup_isSome]
  grind

theorem reject (left right : List Term) :
    (Erlang.maps.«from_keys/2» (Term.list right) Term.true >>= «reject_keys/2» (.list left)) =
      .ok (.list (left.filter (fun x => !excluded right x))) := by
  simp only [Erlang.maps.«from_keys/2», Term.properList?_list, Lynx.Except.ok_bind]
  change «reject_keys/2» (.list left) (.map (index right)) = _
  induction left with
  | nil => unfold «reject_keys/2»; rfl
  | cons head tail ih =>
    conv => lhs; unfold «reject_keys/2»
    cases h : excluded right head <;>
      simp [Term.list, Erlang.erlang.«is_map_key/2», membership, h, Term.true, Term.false, ih]

end Elixir.BeamJQ.ArrayDifferenceLawsTest
