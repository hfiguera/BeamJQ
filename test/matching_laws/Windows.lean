module

public import Elixir.BeamJQ.Evaluator.Matching

@[expose] public section

namespace Elixir.BeamJQ.MatchingLawsTest

open Lynx (Term Dispatcher)
open Elixir.BeamJQ.Evaluator.Matching
open Erlang.erlang

def flag (value : Bool) : Term := if value then Term.true else Term.false

def prefixMatches (relation : α → α → Bool) : List α → List α → Bool
  | _, [] => true
  | [], _ :: _ => false
  | value :: rest, key :: next => relation value key && prefixMatches relation rest next

theorem window_matches_prefix (d : Dispatcher) (equal : Term) (encode : α → Term) (relation : α → α → Bool)
    (compatible : ∀ value key, d.pure equal #[encode value, encode key] = .ok (flag (relation value key)))
    (items pattern : List α) (matched : Bool) :
    «window/4» d (Term.list (items.map encode)) (Term.list (pattern.map encode)) (flag matched) equal =
      .ok (flag (matched && prefixMatches relation items pattern)) := by
  induction pattern generalizing items matched with
  | nil =>
    conv => lhs; unfold «window/4»
    cases items <;> cases matched <;> rfl
  | cons key pattern ih =>
    cases items with
    | nil =>
      conv => lhs; unfold «window/4»
      cases matched <;> rfl
    | cons value items =>
      change «window/4» d (.cons (encode value) (Term.list (items.map encode)))
        (.cons (encode key) (Term.list (pattern.map encode))) (flag matched) equal = _
      conv => lhs; unfold «window/4»
      have step := ih items (matched && relation value key)
      cases matched <;> cases result : relation value key <;>
        simpa [Term.list, prefixMatches, result, compatible, flag, Term.true, Term.false, Lynx.Except.andAlso] using step

def positions (relation : α → α → Bool) (pattern : List α) :
    List α → Int → List Term
  | [], _ => []
  | value :: rest, index =>
    let continuing := positions relation pattern rest (index + 1)
    if prefixMatches relation (value :: rest) pattern then .integer index :: continuing else continuing

def indicesResult (results : List Term) : Term := .tuple #[.atom "ok", .tuple #[.atom "array", Term.list results]]

private theorem reverse_onto (items tail : List Term) :
    Erlang.lists.«reverse/2» (Term.list items) (Term.list tail) = .ok (Term.list (items.reverse ++ tail)) := by
  induction items generalizing tail with
  | nil => rfl
  | cons value rest ih =>
    simpa [Term.list, Erlang.lists.«reverse/2», List.reverse_cons, List.append_assoc] using ih (value :: tail)

theorem indices_checks_every_offset (d : Dispatcher) (equal : Term) (encode : α → Term) (relation : α → α → Bool)
    (compatible : ∀ value key, d.pure equal #[encode value, encode key] = .ok (flag (relation value key)))
    (items : List α) (key : α) (pattern : List α) (index : Int) (reversed : List Term) :
    «indices/5» d (Term.list (items.map encode)) (Term.list ((key :: pattern).map encode)) (.integer index) (Term.list reversed) equal =
      .ok (indicesResult (reversed.reverse ++ positions relation (key :: pattern) items index)) := by
  induction items generalizing index reversed with
  | nil =>
    unfold «indices/5»
    change (Erlang.lists.«reverse/2» (Term.list reversed) (Term.list []) >>= _) = _
    rw [reverse_onto reversed [], Lynx.Except.ok_bind]
    rfl
  | cons value items ih =>
    change «indices/5» d (.cons (encode value) (Term.list (items.map encode)))
      (.cons (encode key) (Term.list (pattern.map encode))) (.integer index) (Term.list reversed) equal = _
    have checked := window_matches_prefix d equal encode relation compatible (value :: items) (key :: pattern) true
    change «window/4» d (.cons (encode value) (Term.list (items.map encode)))
      (.cons (encode key) (Term.list (pattern.map encode))) (.atom "true") equal =
      .ok (flag (prefixMatches relation (value :: items) (key :: pattern))) at checked
    conv => lhs; unfold «indices/5»; dsimp only [Term.list]
    rw [checked, Lynx.Except.ok_bind]
    cases matchFound : prefixMatches relation (value :: items) (key :: pattern)
    · simpa [positions, matchFound, flag, Term.false, «+/2_integers»] using ih (index + 1) reversed
    · simpa [positions, matchFound, flag, Term.true, «+/2_integers», Term.list, List.reverse_cons, List.append_assoc] using
        ih (index + 1) (.integer index :: reversed)

end Elixir.BeamJQ.MatchingLawsTest
