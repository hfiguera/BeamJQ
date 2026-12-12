module

public import ArraySpans
public import Elixir.BeamJQ.Path

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Term)
open Erlang.erlang
open Elixir.BeamJQ.Path

theorem append_array_items (left right : List Term) :
    «++/2» (Term.list left) (Term.list right) = .ok (Term.list (left ++ right)) := by
  induction left with
  | nil => rfl
  | cons head tail ih => simp [Term.list, «++/2», ih]

theorem bounded_integer_index (index : Int)
    (low : -2147483648 ≤ index) (high : index ≤ 2147483647) :
    «index/1» (.integer index) = .ok (.integer index) := by
  unfold «index/1»
  simp [«is_integer/1», «>=/2_integers», «=</2_integers», low, high, Term.true]

private theorem at_prefix (left right : List Term) (child : Term) :
    «array_at_position/2» (Term.list (left ++ child :: right)) (.integer left.length) = .ok child := by
  induction left with
  | nil => unfold «array_at_position/2»; rfl
  | cons head tail ih =>
    change «array_at_position/2» (.cons head (Term.list (tail ++ child :: right)))
      (.integer ((tail.length : Int) + 1)) = _
    rw [«array_at_position/2»]
    · simpa [«-/2_integers»] using ih
    · intro impossible
      have := Term.integer.inj impossible
      omega

private theorem replace_at_prefix (left right : List Term) (old new : Term) :
    Elixir.List.«do_replace_at/3» (Term.list (left ++ old :: right)) (.integer left.length) new =
      .ok (Term.list (left ++ new :: right)) := by
  induction left with
  | nil => unfold Elixir.List.«do_replace_at/3»; rfl
  | cons head tail ih =>
    change Elixir.List.«do_replace_at/3» (.cons head (Term.list (tail ++ old :: right)))
      (.integer ((tail.length : Int) + 1)) new = _
    rw [Elixir.List.«do_replace_at/3»]
    · simp [«-/2_integers», ih, Term.list]
    · intro impossible
      have := Term.integer.inj impossible
      omega

private def parent (items : List Term) : Term := .tuple #[.atom "array", Term.list items]
private def okResult (value : Term) : Term := .tuple #[.atom "ok", value]

private theorem normalize_alias (left right : List Term) (child : Term) (selector : Int)
    (alias : selector = left.length ∨ selector = -((right.length : Int) + 1)) :
    «normalize_index/2» (.integer selector) (.integer (left ++ child :: right).length) =
      .ok (.integer left.length) := by
  unfold «normalize_index/2» Elixir.BeamJQ.ArrayDeletion.«position/2»
  have notNegative : ¬ ((left.length : Int) < 0) := by omega
  rcases alias with rfl | rfl
  · simp [«</2_integers», notNegative, Term.false]
  · simp [«</2_integers», «+/2_integers», Term.true]
    omega

theorem reads_signed_alias (left right : List Term) (child : Term) (selector : Int)
    (alias : selector = left.length ∨ selector = -((right.length : Int) + 1))
    (low : -2147483648 ≤ selector) (high : selector ≤ 2147483647) :
    «access/2» (.tuple #[.atom "array", Term.list (left ++ child :: right)]) (.integer selector) =
      .ok (.tuple #[.atom "ok", child]) := by
  let values := left ++ child :: right
  have inRange := bounded_integer_index selector low high
  have observed : «array_at/2» (Term.list values) (.integer selector) = .ok child := by
    unfold «array_at/2»
    by_cases negative : selector < 0
    · have normalized := normalize_alias left right child selector alias
      have nonnegative : ¬ ((left.length : Int) < 0) := by omega
      simp [«</2_integers», negative, Term.true, array_length]
      change («normalize_index/2» (.integer selector) (.integer values.length) >>= _) = _
      rw [normalized, Lynx.Except.ok_bind]
      simp [«</2_integers», nonnegative, Term.false, values, at_prefix]
    · have absolute : selector = left.length := alias.resolve_right (by omega)
      rw [absolute]
      simp [«</2_integers», Term.false, values, at_prefix]
  change «access/2» (parent values) (.integer selector) = _
  conv => lhs; unfold «access/2» parent
  change «access/2» (Term.list values) (.integer selector) = _
  generalize values = items at observed ⊢
  cases items <;> unfold «access/2» <;>
    simp [«is_list/1», «is_number/1», Term.true, inRange, observed]

theorem writes_signed_alias (left right : List Term) (old new : Term) (selector : Int)
    (alias : selector = left.length ∨ selector = -((right.length : Int) + 1))
    (low : -2147483648 ≤ selector) (high : selector ≤ 2147483647)
    (limit : left.length ≤ 536870911) :
    «put/3» (.tuple #[.atom "array", Term.list (left ++ old :: right)]) (.integer selector) new =
      .ok (.tuple #[.atom "ok", .tuple #[.atom "array", Term.list (left ++ new :: right)]]) := by
  let values := left ++ old :: right
  have inRange := bounded_integer_index selector low high
  have normalized := normalize_alias left right old selector alias
  have nonnegative : ¬ ((left.length : Int) < 0) := by omega
  have withinLimit : ¬ ((left.length : Int) > 536870911) := by omega
  have writable : «write_index/2» (.integer selector) (.integer values.length) =
      .ok (okResult (.integer left.length)) := by
    unfold «write_index/2»
    rw [inRange, Lynx.Except.ok_bind]
    change («normalize_index/2» (.integer selector) (.integer values.length) >>= _) = _
    rw [normalized, Lynx.Except.ok_bind]
    simp [«write_position/1», «</2_integers», «>/2_integers», nonnegative, withinLimit, Term.false, okResult]
  have replaced : Elixir.List.«replace_at/3» (Term.list values) (.integer left.length) new =
      .ok (Term.list (left ++ new :: right)) := by
    unfold Elixir.List.«replace_at/3»
    simpa [«is_integer/1», «</2_integers», nonnegative, Term.true, Term.false, values, array_is_list] using
      replace_at_prefix left right old new
  have room : (left.length : Int) < values.length := by simp [values]; omega
  have written : «put_index/3» (Term.list values) (.integer selector) new =
      .ok (okResult (parent (left ++ new :: right))) := by
    unfold «put_index/3»
    rw [array_length, Lynx.Except.ok_bind, writable, Lynx.Except.ok_bind]
    simp [«</2_integers», room, replaced, okResult, parent]
  change «put/3» (parent values) (.integer selector) new = _
  conv => lhs; unfold «put/3» parent
  change «put/3» (Term.list values) (.integer selector) new = _
  generalize values = items at written ⊢
  cases items <;> unfold «put/3» <;>
    simp [«is_list/1», «is_number/1», «is_map/1», «is_binary/1», «==/2», «=:=/2»,
      Term.true, Term.false, written, okResult, parent]

end Elixir.BeamJQ.IEEEPathOrderLawsTest
