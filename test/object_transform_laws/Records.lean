module

public import OrderedEntries
public import Elixir.BeamJQ.ObjectTransformLawsTest

@[expose] public section

namespace Elixir.BeamJQ.ObjectTransformLawsTest

open Lynx (Term Dispatcher)
open Elixir.BeamJQ.ObjectLawsTest (orderedObject ordered_entries pair)
open Elixir.BeamJQ.Object
open Erlang.erlang

abbrev Fields := List (Term × Term)
abbrev dispatch (fuel : Nat) := Dispatcher.ofTable Erlang.program.fun_table fuel

-- Some carries the forward traversal order. None uses native map enumeration.
structure Obj where
  fields : Fields
  order : Option (List Term)

def Obj.encode (o : Obj) : Term :=
  match o.order with
  | none => .map o.fields
  | some ks => orderedObject (.map o.fields) ks.reverse

def Obj.valid (o : Obj) : Prop :=
  match o.order with
  | none => Term.mapLookup o.fields (.atom "__struct__") = none
  | some ks => ∀ k ∈ ks, (Term.mapLookup o.fields k).isSome

def get (fs : Fields) (k : Term) := (Term.mapLookup fs k).getD (.atom "nil")

def Obj.entries (o : Obj) : Fields :=
  match o.order with
  | none => Term.mapEntries o.fields
  | some ks => ks.map fun k => (k, get o.fields k)

def Obj.keys (o : Obj) := o.order.getD ((Term.mapEntries o.fields).map Prod.fst)

theorem enumerated (fuel : Nat) (o : Obj) (valid : o.valid) :
    «entries/1» (dispatch fuel) o.encode = .ok (.list (o.entries.map pair)) := by
  obtain ⟨fs, _ | ks⟩ := o
  · change Term.mapLookup fs (.atom "__struct__") = none at valid
    simp [«entries/1», Obj.encode, Obj.entries, Term.getMapKeys_map, valid]
    rfl
  · have found : ∀ e ∈ ks.map (fun k => (k, get fs k)), «map_get/2» e.1 (.map fs) = .ok e.2 := by
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      have hit : (Term.mapLookup fs k).isSome := valid k hk
      cases h : Term.mapLookup fs k <;> simp [h, «map_get/2», get] at hit ⊢
    simpa [Obj.entries, Obj.encode, Function.comp_def] using ordered_entries fuel _ _ found

theorem reverse (xs acc : List Term) :
    Erlang.lists.«reverse/2» (.list xs) (.list acc) = .ok (.list (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => rw [List.reverse_cons, List.append_assoc]; exact ih (x :: acc)

theorem reversed (xs : List Term) :
    Erlang.lists.«reverse/1» (.list xs) = .ok (.list xs.reverse) := by
  match xs with
  | [] | [_] | [_,_] => rfl
  | x :: y :: z :: rest =>
    change Erlang.lists.«reverse/2» (.list (z :: rest)) (.list [y,x]) = _
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] using
      reverse (z :: rest) [y,x]

-- The list branch of Enum.reduce uses the supplied callback, including
-- its captured depth. No generic Enumerable protocol call is needed.
def loop (fuel : Nat) (es : Fields) (acc callback : Term) :=
  Elixir.Enum.«-reduce/3-lists^foldl/2-/3» (dispatch fuel) (.list (es.map pair)) acc callback

theorem reduce (fuel : Nat) (es : Fields) (acc callback : Term) :
    Elixir.Enum.«reduce/3» (dispatch fuel) (.list (es.map pair)) acc callback =
      loop fuel es acc callback := by cases es <;> rfl

theorem loop_cons (fuel : Nat) (e : Term × Term) (es : Fields) (acc cb : Term) :
    loop fuel (e :: es) acc cb =
      ((dispatch fuel).pure cb #[pair e, acc] >>= fun next => loop fuel es next cb) := by
  unfold loop
  rw [Elixir.Enum.«-reduce/3-lists^foldl/2-/3».eq_def]; rfl

theorem loop_nil (fuel : Nat) (acc cb : Term)
    (arity : «is_function/2» cb (.integer 2) = .ok Term.true) :
    loop fuel [] acc cb = .ok acc := by
  unfold loop
  rw [Elixir.Enum.«-reduce/3-lists^foldl/2-/3».eq_def]
  simp [arity, Term.true, Term.list]

end Elixir.BeamJQ.ObjectTransformLawsTest
