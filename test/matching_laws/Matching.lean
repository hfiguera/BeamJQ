module

public import Elixir.BeamJQ.MatchingLawsTest
public import Elixir.BeamJQ.Evaluator.Matching
public import Elixir.BeamJQ.Resolver
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.MatchingLawsTest

open Lynx (Term Dispatcher)
open Elixir.BeamJQ.Evaluator.Matching
open Erlang.erlang

theorem search_and_inside_law (pattern container slot : Term) :
    «search_and_inside_lowering:ensures/3» pattern container slot = .ok Term.true := by
  simp [«search_and_inside_lowering:ensures/3», Elixir.BeamJQ.Resolver.«index_filter/2»,
    Elixir.BeamJQ.Resolver.«inside_filter/2», «=:=/2», Lynx.Except.andAlso, Term.true]

theorem final_slot_is_last_match (values : List Term) :
    (values.drop (values.length - 1)).head? = values.getLast? := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
    cases rest with
    | nil => rfl
    | cons next tail =>
      simpa [List.getLast?_cons] using ih

def flag (value : Bool) : Term := if value then Term.true else Term.false

def prefixMatches (relation : Term → Term → Bool) : List Term → List Term → Bool
  | _, [] => true
  | [], _ :: _ => false
  | value :: rest, key :: next => relation value key && prefixMatches relation rest next

theorem window_matches_prefix (d : Dispatcher) (equal : Term) (relation : Term → Term → Bool)
    (compatible : ∀ value key, d.pure equal #[value, key] = .ok (flag (relation value key)))
    (items pattern : List Term) (matched : Bool) :
    «window/4» d (Term.list items) (Term.list pattern) (flag matched) equal =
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
      conv => lhs; unfold «window/4»
      have step := ih items (matched && relation value key)
      cases matched <;> cases result : relation value key <;>
        simpa [Term.list, prefixMatches, result, compatible, flag, Term.true, Term.false, Lynx.Except.andAlso] using step

def positions (relation : Term → Term → Bool) (pattern : List Term) :
    List Term → Int → List Term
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

theorem indices_checks_every_offset (d : Dispatcher) (equal : Term) (relation : Term → Term → Bool)
    (compatible : ∀ value key, d.pure equal #[value, key] = .ok (flag (relation value key)))
    (items : List Term) (key : Term) (pattern : List Term) (index : Int) (reversed : List Term) :
    «indices/5» d (Term.list items) (Term.list (key :: pattern)) (.integer index) (Term.list reversed) equal =
      .ok (indicesResult (reversed.reverse ++ positions relation (key :: pattern) items index)) := by
  induction items generalizing index reversed with
  | nil =>
    unfold «indices/5»
    change (Erlang.lists.«reverse/2» (Term.list reversed) (Term.list []) >>= _) = _
    rw [reverse_onto reversed [], Lynx.Except.ok_bind]
    rfl
  | cons value items ih =>
    have checked := window_matches_prefix d equal relation compatible (value :: items) (key :: pattern) true
    change «window/4» d (.cons value (Term.list items)) (.cons key (Term.list pattern)) (.atom "true") equal =
      .ok (flag (prefixMatches relation (value :: items) (key :: pattern))) at checked
    conv => lhs; unfold «indices/5»; dsimp only [Term.list]
    rw [checked, Lynx.Except.ok_bind]
    cases matchFound : prefixMatches relation (value :: items) (key :: pattern)
    · simpa [positions, matchFound, flag, Term.false, «+/2_integers»] using ih (index + 1) reversed
    · simpa [positions, matchFound, flag, Term.true, «+/2_integers», Term.list, List.reverse_cons, List.append_assoc] using
        ih (index + 1) (.integer index :: reversed)

theorem membership_uses_any_item (d : Dispatcher) (compare depth : Term) (relation : Term → Term → Bool)
    (compatible : ∀ value key, d.pure compare #[value, key, depth] = .ok (flag (relation value key)))
    (items : List Term) (pattern : Term) :
    «contains_item/4» d (Term.list items) pattern depth compare = .ok (flag (items.any (relation · pattern))) := by
  induction items with
  | nil =>
    unfold «contains_item/4»
    rfl
  | cons item rest ih =>
    conv => lhs; unfold «contains_item/4»
    cases result : relation item pattern <;>
      simp [compatible, flag, result, Term.true, Term.false, ih]

theorem containment_checks_every_requested_item (d : Dispatcher) (compare depth : Term) (relation : Term → Term → Bool)
    (compatible : ∀ value key, d.pure compare #[value, key, depth] = .ok (flag (relation value key)))
    (items pattern : List Term) :
    «contains_items/4» d (Term.list items) (Term.list pattern) depth compare =
      .ok (flag (pattern.all fun key => items.any (relation · key))) := by
  induction pattern with
  | nil =>
    unfold «contains_items/4»
    rfl
  | cons key rest ih =>
    have found := membership_uses_any_item d compare depth relation compatible items key
    conv => lhs; unfold «contains_items/4»
    cases result : items.any (relation · key) <;>
      simp [found, flag, result, Term.true, Term.false, ih]

def fieldPatterns (entries : List (Term × Term)) : Term :=
  Term.list (entries.map fun (key, filter) => .tuple #[key, filter])

theorem containment_checks_every_requested_field (d : Dispatcher) (compare depth fields : Term)
    (lookup : Term → Term) (relation : Term → Term → Bool)
    (reads : ∀ key, Elixir.Map.«get/3» fields key (.atom "missing") = .ok (lookup key))
    (compatible : ∀ value key, d.pure compare #[value, key, depth] = .ok (flag (relation value key)))
    (pattern : List (Term × Term)) :
    «contains_fields/4» d fields (fieldPatterns pattern) depth compare =
      .ok (flag (pattern.all fun (key, expected) => relation (lookup key) expected)) := by
  induction pattern with
  | nil =>
    unfold «contains_fields/4»
    rfl
  | cons entry rest ih =>
    obtain ⟨key, expected⟩ := entry
    change «contains_fields/4» d fields (fieldPatterns ((key, expected) :: rest)) depth compare =
      .ok (flag (relation (lookup key) expected && rest.all (fun (k, value) => relation (lookup k) value)))
    conv => lhs; unfold «contains_fields/4»
    cases result : relation (lookup key) expected <;>
      simp [fieldPatterns, Term.list, reads, compatible, result, flag, Term.true, Term.false]
    simpa only [fieldPatterns, flag, Bool.true_and, Term.true, Term.false] using ih

private def equalFn : Term := .function false "Elixir.BeamJQ.MatchingLawsTest" "equal" 2 #[]
private def equalAt : Term := .function false "Elixir.BeamJQ.MatchingLawsTest" "equal_at_depth" 3 #[]
private def testDispatch (depth : Nat) := Dispatcher.ofTable Erlang.program.fun_table depth
private def exactMatch (left right : Term) : Bool := Term.equalExact (left.fuel right) left right

private theorem test_equality (depth : Nat) (left right : Term) :
    (testDispatch depth).pure equalFn #[left,right] = .ok (flag (exactMatch left right)) := by
  unfold testDispatch equalFn
  rw [Erlang.program.«Elixir.BeamJQ.MatchingLawsTest:equal/2».pure]
  rfl

private theorem test_nested (depth : Nat) (left right currentDepth : Term) :
    (testDispatch depth).pure equalAt #[left,right,currentDepth] = .ok (flag (exactMatch left right)) := by
  unfold testDispatch equalAt
  rw [Erlang.program.«Elixir.BeamJQ.MatchingLawsTest:equal_at_depth/3».pure]
  rfl

theorem overlaps_law (depth : Nat) (value : Term) :
    Lynx.apply «finds_overlapping_windows:ensures/1» Erlang.program.fun_table depth value = .ok Term.true := by
  have found := indices_checks_every_offset (testDispatch depth) equalFn exactMatch (test_equality depth)
    [value,value,value] value [value] 0 []
  unfold Lynx.apply «finds_overlapping_windows:ensures/1»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («indices/5» (testDispatch depth) (Term.list [value,value,value]) (Term.list [value,value])
    (.integer 0) .nil equalFn >>= _) = _
  rw [found, Lynx.Except.ok_bind]
  simp [positions, prefixMatches, exactMatch, indicesResult, «=:=/2»]

theorem reuses_member_law (depth : Nat) (value : Term) :
    Lynx.apply «array_contains_may_reuse_a_match:ensures/1» Erlang.program.fun_table depth value = .ok Term.true := by
  have found := containment_checks_every_requested_item (testDispatch depth) equalAt (.integer 0)
    exactMatch (fun left right => test_nested depth left right _) [value] [value,value]
  unfold Lynx.apply «array_contains_may_reuse_a_match:ensures/1»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («contains_items/4» (testDispatch depth) (Term.list [value]) (Term.list [value,value])
    (.integer 0) equalAt >>= _) = _
  rw [found, Lynx.Except.ok_bind]
  simp [exactMatch, flag, «=:=/2», Term.true]

theorem missing_field_law (depth : Nat) (value : Term) :
    Lynx.apply «object_containment_checks_missing_fields:ensures/1» Erlang.program.fun_table depth value = .ok Term.true := by
  have found := containment_checks_every_requested_field (testDispatch depth) equalAt (.integer 0) (.map [])
    (fun _ => .atom "missing") exactMatch (by intro key; rfl)
    (fun left right => test_nested depth left right _) [(.atom "key", value)]
  unfold Lynx.apply «object_containment_checks_missing_fields:ensures/1»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («contains_fields/4» (testDispatch depth) (.map []) (fieldPatterns [(.atom "key", value)])
    (.integer 0) equalAt >>= _) = _
  rw [found, Lynx.Except.ok_bind]
  by_cases same : Term.compareExact ((Term.atom "missing").fuel value) (.atom "missing") value = .eq <;>
    simp [exactMatch, flag, «=:=/2», same, Term.true, Term.false]

end Elixir.BeamJQ.MatchingLawsTest
