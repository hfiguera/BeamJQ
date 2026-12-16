module

public import Elixir.BeamJQ.ArraySearchLawsTest
public import Elixir.BeamJQ.Ordering
public import Erlang.program
public import SearchModel

@[expose] public section

namespace Elixir.BeamJQ.ArraySearchLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.ArraySearch
open Erlang.erlang Elixir.BeamJQ.Ordering

theorem boolean_target (target : Term) (typed : «is_boolean/1» target = .ok Term.true) :
    target = Term.true ∨ target = Term.false := by
  cases target <;> simp [«is_boolean/1», Term.true, Term.false] at typed
  case atom name =>
    by_cases yes : name = "true" <;> by_cases no : name = "false" <;>
      simp_all [Term.true, Term.false]

theorem tagged_search (dispatch : Lynx.Dispatcher) (items : List Term) (target : Term) :
    «search/2» dispatch (.tuple #[.atom "array", .list items]) target =
      «search/2» dispatch (.list items) target := by
  rw [«search/2»]

def bounded : Term := .function true "Elixir.BeamJQ.Comparison" "compare_bounded" 2 #[]

theorem list_search_uses_tuple (dispatch : Lynx.Dispatcher) (items : List Term) (target index : Term)
    (fits : items.length < 2 ^ 24)
    (searched : «search/3» dispatch (.tuple items.toArray) target bounded =
      .ok (.tuple #[.atom "ok", index])) :
    «search/2» dispatch (Term.list items) target = .ok (.tuple #[.atom "ok", index]) := by
  unfold bounded at searched
  have converted : «list_to_tuple/1» (Term.list items) = .ok (.tuple items.toArray) := by
    simp [«list_to_tuple/1», fits]
  cases items <;> rw [«search/2»] <;>
    simp [Term.list, «is_list/1», converted, searched, Term.true] at *

def depthError : Term :=
  .tuple #[.atom "error", .map [
    (.atom "__exception__", .atom "true"),
    (.atom "__struct__", .atom "Elixir.BeamJQ.RuntimeError"),
    (.atom "exit_status", .atom "nil"),
    (.atom "message", .bitstring "Comparison too deep".toUTF8 0 (Term.Bitstring.valid_aligned _)),
    (.atom "payload", .atom "message")]]

theorem depth_error (dispatch : Lynx.Dispatcher) (items : List Term) (target : Term)
    (fits : items.length < 2 ^ 24)
    (searched : «search/3» dispatch (.tuple items.toArray) target bounded =
      .ok (.atom "too_deep")) :
    «search/2» dispatch (Term.list items) target = .ok depthError := by
  unfold bounded at searched
  have converted : «list_to_tuple/1» (Term.list items) = .ok (.tuple items.toArray) := by
    simp [«list_to_tuple/1», fits]
  cases items <;> rw [«search/2»] <;>
    simp [Term.list, «is_list/1», converted, searched, Term.true,
      Elixir.BeamJQ.RuntimeError.«comparison_too_deep/0»] at * <;> rfl

-- Only probes on the chosen branch matter. An unreachable deep key need
-- not fail a search, and the input need not be sorted for error propagation.
inductive ReachesDepthError (dispatch : Lynx.Dispatcher) (entries target : Term) : Int → Int → Prop
  | here {lo hi : Int} (start : 0 ≤ lo) (nonempty : lo < hi)
      (failed : probe dispatch entries target bounded ((lo + hi) / 2) = .ok (.atom "too_deep")) :
      ReachesDepthError dispatch entries target lo hi
  | left {lo hi : Int} (start : 0 ≤ lo) (nonempty : lo < hi)
      (less : probe dispatch entries target bounded ((lo + hi) / 2) = .ok (.atom "lt"))
      (rest : ReachesDepthError dispatch entries target lo ((lo + hi) / 2)) :
      ReachesDepthError dispatch entries target lo hi
  | right {lo hi : Int} (start : 0 ≤ lo) (nonempty : lo < hi)
      (greater : probe dispatch entries target bounded ((lo + hi) / 2) = .ok (.atom "gt"))
      (rest : ReachesDepthError dispatch entries target ((lo + hi) / 2 + 1) hi) :
      ReachesDepthError dispatch entries target lo hi

theorem reached_error (dispatch : Lynx.Dispatcher) (items : List Term) (target : Term)
    (fits : items.length < 2 ^ 24)
    (path : ReachesDepthError dispatch (.tuple items.toArray) target 0 items.length) :
    «search/2» dispatch (.list items) target = .ok depthError ∧
    «search/2» dispatch (.tuple #[.atom "array", .list items]) target = .ok depthError := by
  have fails {lo hi : Int} (steps : ReachesDepthError dispatch (.tuple items.toArray) target lo hi) :
      «seek/5» dispatch (.tuple items.toArray) target bounded (.integer lo) (.integer hi) =
        .ok (.atom "too_deep") := by
    induction steps with
    | here start nonempty failed =>
      rw [seek_probes_midpoint _ _ _ _ _ _ start nonempty, failed, Lynx.Except.ok_bind]
      rfl
    | left start nonempty less _ ih | right start nonempty less _ ih =>
      rw [seek_probes_midpoint _ _ _ _ _ _ start nonempty, less, Lynx.Except.ok_bind]
      exact ih
  rw [tagged_search, and_self]
  apply depth_error _ _ _ fits
  change «seek/5» dispatch _ _ bounded (.integer 0) (.integer items.toArray.size) = _
  rw [List.size_toArray]
  exact fails path

-- Discharge a probe premise directly from the bounded production comparison.
theorem production_probe (depth : Nat) (items : List Term) (target : Term) (i : Int)
    (nonnegative : 0 ≤ i) (inside : i.toNat < items.length) :
    probe (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth) (.tuple items.toArray)
      target bounded i = Elixir.BeamJQ.Comparison.«compare_bounded/2» target items[i.toNat] := by
  have index : (i + 1).toNat - 1 = i.toNat := by omega
  have positive : 1 ≤ i + 1 := by omega
  have lookup : «element/2» (.integer (i + 1)) (.tuple items.toArray) = .ok items[i.toNat] := by
    simp [«element/2», index, positive, inside]
  unfold probe
  rw [lookup, Lynx.Except.ok_bind, bounded,
    Erlang.program.«Elixir.BeamJQ.Comparison:compare_bounded/2».pure]
  rfl

theorem oversized_search (dispatch : Lynx.Dispatcher) (items : List Term) (target : Term)
    (oversized : 2 ^ 24 ≤ items.length) :
    «search/2» dispatch (.list items) target = .error (.error (.atom "badarg")) ∧
    «search/2» dispatch (.tuple #[.atom "array", .list items]) target = .error (.error (.atom "badarg")) := by
  rw [tagged_search, and_self]
  have converted : «list_to_tuple/1» (.list items) = .error (.error (.atom "badarg")) := by
    simp [«list_to_tuple/1», Nat.not_lt.mpr oversized]
  cases items <;> rw [«search/2»] <;> simp [Term.list, «is_list/1», converted, Term.true] at *

end Elixir.BeamJQ.ArraySearchLawsTest
