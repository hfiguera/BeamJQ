module

public import Entries

@[expose] public section

namespace Elixir.BeamJQ.ObjectTransformLawsTest

open Lynx (Term)
open Elixir.BeamJQ.ObjectLawsTest (orderedObject pair)
open Elixir.BeamJQ.Object
open Erlang.erlang

structure Acc where
  fields : Fields
  keys : List Term

def Acc.obj (s : Acc) : Obj := ⟨s.fields, some s.keys⟩
def Acc.encode (s : Acc) : Term := s.obj.encode
def initial (o : Obj) : Acc := ⟨o.fields, o.keys⟩

-- Keep the first position of every key, even when the old value is null.
def write (s : Acc) (k v : Term) : Acc :=
  ⟨Term.mapPut k v s.fields,
   if (Term.mapLookup s.fields k).isSome then s.keys else s.keys ++ [k]⟩

theorem from_input (o : Obj) (valid : o.valid) :
    «from_map/1» o.encode = .ok (initial o).encode := by
  obtain ⟨fs, _ | ks⟩ := o
  · change Term.mapLookup fs (.atom "__struct__") = none at valid
    cases fs with
    | nil => simp [initial, Acc.encode, Acc.obj, Obj.keys, Obj.encode]; rfl
    | cons e es =>
      have diff : «==/2» (.map (e :: es)) (.map []) = .ok Term.false := by
        simp [«==/2», Term.false]
      simp [«from_map/1», Obj.encode, Term.getMapKeys_map, valid, diff, Term.false]
      change (Erlang.lists.«reverse/2» (.list ((Term.mapEntries (e :: es)).map Prod.fst)) (.list []) >>= _) = _
      rw [reverse, List.append_nil]; rfl
  · rfl

theorem write_step (s : Acc) (k v : Term) :
    «put/3» s.encode k v = .ok (write s k v).encode := by
  unfold «put/3»
  change ((«is_map_key/2» k (.map s.fields) >>= _) >>= _) = _
  cases h : Term.mapLookup s.fields k <;> simp [«is_map_key/2», h, write, Acc.encode, Acc.obj, Obj.encode] <;> rfl

def overlay (s : Acc) (es : Fields) := es.foldl (fun a p => write a p.1 p.2) s

private def putMember := Term.function false "Elixir.BeamJQ.Operators" "put_member" 2 #[]

private theorem put_all (fuel : Nat) (s : Acc) (es : Fields) :
    loop fuel es s.encode putMember = .ok (overlay s es).encode := by
  induction es generalizing s with
  | nil => exact loop_nil _ _ _ rfl
  | cons e es ih =>
    have step : (dispatch fuel).pure putMember #[pair e, s.encode] =
        .ok (write s e.1 e.2).encode := by
      rw [dispatch, putMember, Erlang.program.«Elixir.BeamJQ.Operators:put_member/2».pure]
      exact write_step _ _ _
    rw [loop_cons, step, Lynx.Except.ok_bind]
    exact ih _

theorem add (fuel : Nat) (l r : Obj) (vl : l.valid) (vr : r.valid) :
    Elixir.BeamJQ.Operators.«binary/3» (dispatch fuel) (.atom "add") l.encode r.encode =
      .ok (ok (overlay (initial l) r.entries).encode) := by
  have op (a b : Fields) :
      Elixir.BeamJQ.Operators.«binary/3» (dispatch fuel) (.atom "add") (.map a) (.map b) =
        (do
          let es ← «entries/1» (dispatch fuel) (.map b)
          let acc ← «from_map/1» (.map a)
          let out ← Elixir.Enum.«reduce/3» (dispatch fuel) es acc putMember
          pure (ok out)) := by rfl
  have start := from_input l vl
  have entries := enumerated fuel r vr
  obtain ⟨a, _ | ak⟩ := l <;> obtain ⟨b, _ | bk⟩ := r <;>
    simp only [Obj.encode, orderedObject] at start entries ⊢ <;>
    rw [op, entries, Lynx.Except.ok_bind, start, Lynx.Except.ok_bind, reduce, put_all] <;> rfl

end Elixir.BeamJQ.ObjectTransformLawsTest
