module

public import IntegerComparison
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

abbrev dispatch (depth : Nat) := Lynx.Dispatcher.ofTable Erlang.program.fun_table depth

-- The ranks only have to explain comparisons with this target.
-- Duplicates are allowed, with any matching index accepted.
theorem ranked_lists (depth : Nat) (items : List Term) (target : Term)
    (key : Int → Int) (targetKey : Int) (fits : items.length < 2 ^ 24)
    (sorted : ∀ i j : Int, 0 ≤ i → i ≤ j → j < (items.length : Int) → key i ≤ key j)
    (consistent : ∀ (i : Int) (_ : 0 ≤ i) (hi : i.toNat < items.length),
      Elixir.BeamJQ.Comparison.«compare_bounded/2» target items[i.toNat] =
        .ok (comparison targetKey (key i))) :
    ∃ answer : SearchAnswer, answer.valid key targetKey items.length ∧
      «search/2» (dispatch depth) (.list items) target = .ok answer.encode ∧
      «search/2» (dispatch depth) (.tuple #[.atom "array", .list items]) target = .ok answer.encode := by
  have probes (i : Int) (lo : 0 ≤ i) (hi : i < (items.toArray.size : Int)) :
      probe (dispatch depth) (.tuple items.toArray) target bounded i =
        .ok (comparison targetKey (key i)) := by
    rw [List.size_toArray] at hi
    rw [dispatch, production_probe _ _ _ _ lo (by omega)]
    exact consistent i lo (by omega)
  obtain ⟨a, result, valid⟩ := search_sorted_tuple (dispatch depth) items.toArray target bounded
    key targetKey (by simpa using sorted) probes
  rw [List.size_toArray] at valid
  refine ⟨a, valid, ?_⟩
  rw [tagged_search, and_self]
  cases a <;> exact list_search_uses_tuple _ _ _ _ fits result

open Elixir.BeamJQ.Comparison Elixir.BeamJQ.IntegerComparison

private theorem integer_value_order (a b : Int) :
    «compare/4» (.integer a) (.integer b) (.integer 0) (.atom "ordering") = .ok (integerOrder a b) := by
  rw [«compare/4».eq_def]
  change «same_type/5» (.integer 3) (.integer a) (.integer b) (.integer 0) (.atom "ordering") = _
  rw [«same_type/5».eq_def]
  exact compare_integers a b

-- Every access in SearchAnswer.valid is in bounds. The default only
-- makes the model's rank function total outside the searched interval.
def rank (ns : List Int) (i : Int) := ns[i.toNat]?.getD 0

theorem search_sorted_integers (depth : Nat) (ns : List Int) (target : Int)
    (sorted : ns.Pairwise (· ≤ ·)) (fits : ns.length < 2 ^ 24) :
    ∃ answer : SearchAnswer, answer.valid (rank ns) target ns.length ∧
      «search/2» (dispatch depth) (.list (ns.map Term.integer)) (.integer target) = .ok answer.encode ∧
      «search/2» (dispatch depth) (.tuple #[.atom "array", .list (ns.map Term.integer)]) (.integer target) =
        .ok answer.encode := by
  have step : ∀ i j : Int, 0 ≤ i → i ≤ j → j < ((ns.map Term.integer).length : Int) →
      rank ns i ≤ rank ns j := by
    intro i j lo le hi
    simp only [List.length_map] at hi
    have a : i.toNat < ns.length := by omega
    have b : j.toNat < ns.length := by omega
    simp [rank, a, b]
    by_cases eq : i = j
    · subst j; exact Int.le_refl _
    exact List.pairwise_iff_getElem.mp sorted _ _ a b (by omega)
  have probes (i : Int) (_ : 0 ≤ i) (hi : i.toNat < (ns.map Term.integer).length) :
      «compare_bounded/2» (.integer target) (ns.map Term.integer)[i.toNat] =
        .ok (comparison target (rank ns i)) := by
    have a : i.toNat < ns.length := by simpa using hi
    rw [List.getElem_map, «compare_bounded/2», integer_value_order]
    simp [rank, a, integerOrder, comparison]
    split
    · rfl
    · split <;> rfl
  simpa using ranked_lists depth (ns.map Term.integer) (.integer target) (rank ns) target
    (by simpa using fits) step probes

-- Search needs a partition relative to the target only. Values in one
-- band need not even be comparable to each other. The equal band [lo,hi)
-- may be empty, which fixes the unique insertion point.
theorem search_partition (depth : Nat) (items : List Term) (target : Term) (lo hi : Int)
    (fits : items.length < 2 ^ 24) (start : 0 ≤ lo) (ordered : lo ≤ hi) (stop : hi ≤ items.length)
    (partitioned : ∀ (i : Int) (_ : 0 ≤ i) (inside : i.toNat < items.length),
      «compare_bounded/2» target items[i.toNat] = .ok
        (if i < lo then .atom "gt" else if i < hi then .atom "eq" else .atom "lt")) :
    ∃ index : Int, (if lo = hi then index = -1 - lo else lo ≤ index ∧ index < hi) ∧
      «search/2» (dispatch depth) (.list items) target = .ok (numbered index) ∧
      «search/2» (dispatch depth) (.tuple #[.atom "array", .list items]) target = .ok (numbered index) := by
  let band (i : Int) : Int := if i < lo then -1 else if i < hi then 0 else 1
  have sorted : ∀ i j : Int, 0 ≤ i → i ≤ j → j < (items.length : Int) → band i ≤ band j := by
    intro i j _ le _
    unfold band
    grind
  have probes (i : Int) (nonnegative : 0 ≤ i) (inside : i.toNat < items.length) :
      «compare_bounded/2» target items[i.toNat] = .ok (comparison 0 (band i)) := by
    rw [partitioned i nonnegative inside]
    unfold band
    split <;> first | rfl | (split <;> rfl)
  obtain ⟨answer, valid, raw, tagged⟩ := ranked_lists depth items target band 0 fits sorted probes
  cases answer with
  | found i =>
    refine ⟨i, ?_, raw, tagged⟩
    have matchKey : band i = 0 := valid.2.2
    unfold band at matchKey
    split at matchKey
    · contradiction
    · split at matchKey <;> split <;> omega
  | insertion i =>
    refine ⟨-1 - i, ?_, raw, tagged⟩
    obtain ⟨nonnegative, inside, before, after⟩ := valid
    have lower : hi ≤ i := by
      by_cases hiBound : hi ≤ i
      · exact hiBound
      have atIndex := after i (Int.le_refl _) (by omega)
      have lt : i < hi := by omega
      simp [band, lt] at atIndex
      split at atIndex <;> omega
    have upper : i ≤ lo := by
      by_cases loBound : i ≤ lo
      · exact loBound
      have atLower := before lo start (by omega)
      simp [band] at atLower
      split at atLower <;> omega
    split <;> omega

end Elixir.BeamJQ.ArraySearchLawsTest
