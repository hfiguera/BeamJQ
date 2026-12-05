module

public import Elixir.BeamJQ.ObjectLawsTest
public import Elixir.BeamJQ.Value
public import Lynx.Modules.Erlang.lists

@[expose] public section

namespace Elixir.BeamJQ.ObjectLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Value Erlang.erlang

def position (index : Nat) : Term := .tuple #[.atom "number", .integer index]

def positions (start length : Nat) : List Term := (List.range' start length).map position

def keyArray (keys : List Term) : Term :=
  .tuple #[.atom "ok", .tuple #[.atom "array", .list keys]]

private theorem reverse_lists (input tail : List Term) :
    Erlang.lists.«reverse/2» (.list input) (.list tail) = .ok (.list (input.reverse ++ tail)) := by
  induction input generalizing tail with
  | nil => rfl
  | cons head rest ih =>
    change Erlang.lists.«reverse/2» (.list rest) (.list (head :: tail)) = _
    rw [ih, List.reverse_cons, List.append_assoc]
    rfl

theorem array_key_walk (items : List Term) (start : Nat) (reversed : List Term) :
    «array_keys/3» (.list items) (.integer start) (.list reversed) =
      .ok (.list (reversed.reverse ++ positions start items.length)) := by
  induction items generalizing start reversed with
  | nil =>
    rw [«array_keys/3».eq_def]
    change Erlang.lists.«reverse/2» (.list reversed) .nil = _
    exact reverse_lists reversed []
  | cons head rest ih =>
    rw [«array_keys/3».eq_def]
    change («+/2» (.integer start) (.integer 1) >>= _) = _
    have step : «+/2» (.integer start) (.integer 1) = .ok (.integer (start + 1 : Nat)) := rfl
    rw [step, Lynx.Except.ok_bind]
    change «array_keys/3» (.list rest) (.integer (start + 1 : Nat)) (.list (position start :: reversed)) = _
    rw [ih, List.reverse_cons, List.append_assoc]
    simp [positions, List.range', List.length_cons]

theorem array_keys_are_positions (items : List Term) :
    «keys/1» (.list items) = .ok (keyArray (positions 0 items.length)) := by
  cases items <;> unfold «keys/1»
  all_goals
    change («array_keys/3» (.list _) (.integer (0 : Nat)) (.list []) >>= _) = _
    rw [array_key_walk _ 0 [], Lynx.Except.ok_bind]
    rfl

theorem tagged_array_keys_are_positions (items : List Term) :
    «keys/1» (.tuple #[.atom "array", .list items]) = .ok (keyArray (positions 0 items.length)) := by
  unfold «keys/1»
  exact array_keys_are_positions items

theorem unsorted_array_keys_are_positions (items : List Term) :
    «keys_unsorted/1» (.list items) = .ok (keyArray (positions 0 items.length)) := by
  cases items <;> exact array_keys_are_positions _

theorem array_keys_law (first second third : Term) :
    «array_keys_visit_every_position:ensures/3» first second third = .ok Term.true := by
  unfold «array_keys_visit_every_position:ensures/3»
  change (do
    let tagged ← «keys/1» (.tuple #[.atom "array", .list [first, second, third]])
    let bare ← «keys_unsorted/1» (.list [first, second, third])
    let empty ← «keys/1» (.list [])
    «=:=/2» (.tuple #[tagged, bare, empty])
      (.tuple #[keyArray [position 0, position 1, position 2], keyArray [position 0, position 1, position 2], keyArray []])) = _
  rw [tagged_array_keys_are_positions [first, second, third], Lynx.Except.ok_bind]
  change («keys_unsorted/1» (.list [first, second, third]) >>= _) = _
  rw [unsorted_array_keys_are_positions [first, second, third], Lynx.Except.ok_bind]
  change («keys/1» (.list []) >>= _) = _
  rw [array_keys_are_positions []]
  rfl

end Elixir.BeamJQ.ObjectLawsTest
