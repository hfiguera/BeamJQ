module

public import Records

@[expose] public section

namespace Elixir.BeamJQ.ObjectTransformLawsTest

open Lynx (Term)
open Elixir.BeamJQ.ObjectLawsTest (orderedObject pair)
open Elixir.BeamJQ.Evaluator.Entries

def bytes (s : String) : Term := .bitstring s.toUTF8 0 (Term.Bitstring.valid_aligned _)
def ok (t : Term) : Term := .tuple #[.atom "ok", t]

def entry (ordered : Bool) (e : Term × Term) : Term :=
  let fields := Term.map [(bytes "key", e.1), (bytes "value", e.2)]
  if ordered then orderedObject fields [bytes "value", bytes "key"] else fields

def output (ordered : Bool) (es : Fields) : Term :=
  let rows := Term.list (es.map (entry ordered))
  ok (if ordered then .tuple #[.atom "array", rows] else rows)

private def emitPair (ordered : Bool) : Term :=
  .function false "Elixir.BeamJQ.Evaluator.Entries"
    (if ordered then "-run/1-fun-0-" else "-public/1-fun-0-") 2 #[]

private theorem push (fuel : Nat) (ordered : Bool) (e : Term × Term) (acc : Term) :
    (dispatch fuel).pure (emitPair ordered) #[pair e, acc] = .ok (.cons (entry ordered e) acc) := by
  unfold dispatch emitPair
  cases ordered <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [Erlang.program.«Elixir.BeamJQ.Evaluator.Entries:-public/1-fun-0-/2».pure]; rfl
  · rw [Erlang.program.«Elixir.BeamJQ.Evaluator.Entries:-run/1-fun-0-/2».pure]; rfl

private theorem collect (fuel : Nat) (ordered : Bool) (es : Fields) (acc : List Term) :
    loop fuel es (.list acc) (emitPair ordered) =
      .ok (.list ((es.map (entry ordered)).reverse ++ acc)) := by
  induction es generalizing acc with
  | nil => exact loop_nil _ _ _ (by cases ordered <;> rfl)
  | cons e es ih =>
    rw [loop_cons, push, Lynx.Except.ok_bind, List.map_cons, List.reverse_cons, List.append_assoc]
    exact ih (entry ordered e :: acc)

theorem internal_entries (fuel : Nat) (o : Obj) (valid : o.valid) :
    «run/1» (dispatch fuel) o.encode = .ok (output true o.entries) := by
  have start := enumerated fuel o valid
  have rows := collect fuel true o.entries []
  rw [List.append_nil] at rows
  obtain ⟨fs, ord⟩ := o
  cases ord <;> (
    unfold «run/1»
    change (Elixir.BeamJQ.Object.«entries/1» _ _ >>= _) = _
    erw [start, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind, reduce]
    erw [rows, Lynx.Except.ok_bind, reversed, List.reverse_reverse]
    rfl)

theorem public_entries (fuel : Nat) (o : Obj) (valid : o.valid) :
    «public/1» (dispatch fuel) o.encode = .ok (output o.order.isSome o.entries) := by
  obtain ⟨fs, _ | ks⟩ := o
  · have plain : Term.mapLookup fs (.atom "__struct__") = none := valid
    have start := enumerated fuel ⟨fs, none⟩ valid
    simp only [Obj.encode, Obj.entries] at start ⊢
    have rows := collect fuel false (Term.mapEntries fs) []
    rw [List.append_nil] at rows
    simp [«public/1», Erlang.erlang.«is_list/1», Term.false, Term.getMapKeys_map, plain, start, reduce]
    erw [rows, Lynx.Except.ok_bind, reversed, List.reverse_reverse]
    rfl
  · exact internal_entries fuel ⟨fs, some ks⟩ valid

theorem public_law (value : Term) :
    ∃ bound : Nat, ∀ fuel : Nat, bound ≤ fuel →
      Lynx.apply «public_entry:ensures/1» Erlang.program.fun_table fuel value = .ok Term.true := by
  refine ⟨0, fun fuel _ => ?_⟩
  have h := public_entries fuel ⟨[(bytes "k", value)], none⟩ rfl
  simp only [Obj.entries, Term.mapEntries_singleton] at h
  unfold Lynx.apply «public_entry:ensures/1»
  change («public/1» _ _ >>= _) = _
  erw [h, Lynx.Except.ok_bind]
  let t := output false [(bytes "k", value)]
  change Erlang.erlang.«=:=/2» t t = _
  simp [Erlang.erlang.«=:=/2»]

theorem ordered_law (value : Term) :
    ∃ bound : Nat, ∀ fuel : Nat, bound ≤ fuel →
      Lynx.apply «ordered_entry:ensures/1» Erlang.program.fun_table fuel value = .ok Term.true := by
  refine ⟨0, fun fuel _ => ?_⟩
  let o : Obj := ⟨[(bytes "k", value)], some [bytes "k"]⟩
  have valid : o.valid := by simp [o, Obj.valid, Term.mapLookup_cons]
  unfold Lynx.apply «ordered_entry:ensures/1»
  change («run/1» _ o.encode >>= _) = _
  rw [internal_entries fuel o valid, Lynx.Except.ok_bind]
  change Erlang.erlang.«=:=/2» (output true o.entries) (output true o.entries) = _
  simp [Erlang.erlang.«=:=/2»]

end Elixir.BeamJQ.ObjectTransformLawsTest
