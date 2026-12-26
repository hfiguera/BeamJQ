module

public import MergeModel

@[expose] public section

namespace Elixir.BeamJQ.ObjectTransformLawsTest

open Lynx (Term)
open Elixir.BeamJQ.ObjectLawsTest (pair)
open Elixir.BeamJQ.Operators
open Erlang.erlang

def returned : Option Term → Except Lynx.Exception Term
  | some t => .ok t
  | none => .error (.throw (.atom "merge_too_deep"))

def Rule (fuel depth : Nat) (child : Child) : Prop :=
  ∀ x y, Safe x → Safe y →
    «merge_member/3» (dispatch fuel) x y (.integer depth) = returned (child x y) ∧
    ∀ t, child x y = some t → Safe t

def callback (depth : Nat) :=
  Term.function false "Elixir.BeamJQ.Operators" "-merge_objects/3-fun-0-" 2 #[.integer depth]

variable {fuel depth : Nat} {child : Child}

private theorem get_value (fs : Fields) (k : Term) :
    Elixir.Map.«get/2» (.map fs) k = .ok (get fs k) := by
  unfold Elixir.Map.«get/2» Elixir.Map.«get/3»
  simp [Term.getMapKeys_map]
  cases h : Term.mapLookup fs k <;> simp [get, h]

theorem visit (fuel depth : Nat) (s : Acc) (k v : Term) :
    (dispatch (fuel+1)).pure (callback depth) #[pair (k,v), s.encode] =
      («merge_member/3» (dispatch fuel) (get s.fields k) v (.integer (↑(depth+1 : Nat))) >>=
        Elixir.BeamJQ.Object.«put/3» s.encode k) := by
  rw [dispatch, callback, Erlang.program.«Elixir.BeamJQ.Operators:-merge_objects/3-fun-0-/2».pure]
  unfold «-merge_objects/3-fun-0-/3»
  change (Elixir.Map.«get/2» (.map s.fields) k >>= _) = _
  rw [get_value, Lynx.Except.ok_bind, «+/2_integers», Lynx.Except.ok_bind, Int.natCast_add_one]

theorem merge_fold (rule : Rule fuel (depth+1) child) (es : Fields) (s : Acc)
    (ready : Ready s) (safe : ∀ e ∈ es, Safe e.2) :
    loop (fuel+1) es s.encode (callback depth) = returned ((combine child es s).map Acc.encode) ∧
      ∀ out, combine child es s = some out → Ready out := by
  induction es generalizing s with
  | nil =>
    exact ⟨loop_nil _ _ _ rfl, fun _ h => by cases h; exact ready⟩
  | cons e es ih =>
    obtain ⟨k,v⟩ := e
    obtain ⟨step, keeps⟩ := rule (get s.fields k) v (read_safe ready.2 k) (safe _ List.mem_cons_self)
    rw [loop_cons, visit, step, combine]
    cases h : child (get s.fields k) v with
    | none => exact ⟨rfl, fun _ h => by contradiction⟩
    | some value =>
      have next := write_ready ready k value (keeps value h)
      rw [returned, Lynx.Except.ok_bind, write_step, Lynx.Except.ok_bind]
      exact ih _ next (fun e he => safe e (List.mem_cons_of_mem _ he))

theorem merge_level (within : depth ≤ 10000) (rule : Rule fuel (depth+1) child) (l r : Obj)
    (vl : l.valid) (vr : r.valid) (cl : Children l.fields) (cr : Children r.fields) :
    «merge_objects/3» (dispatch (fuel+1)) l.encode r.encode (.integer depth) =
      returned (merge child l r) ∧ ∀ v, merge child l r = some v → Safe v := by
  obtain ⟨fold, preserves⟩ := merge_fold rule r.entries (initial l) (initial_ready l vl cl) (entry_safe r vr cr)
  constructor
  · have bound : ¬(depth : Int) > 10000 := by omega
    unfold «merge_objects/3»
    simp only [«>/2_integers», bound, ↓reduceIte]
    change (Elixir.BeamJQ.Object.«entries/1» _ r.encode >>= _) = _
    rw [enumerated _ _ vr, Lynx.Except.ok_bind, from_input _ vl, Lynx.Except.ok_bind,
      Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, reduce]
    exact fold
  · intro v h
    obtain ⟨out, found, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .obj out.obj (preserves out found).1 (preserves out found).2

end Elixir.BeamJQ.ObjectTransformLawsTest
