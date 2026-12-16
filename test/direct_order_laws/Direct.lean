module

public import Elixir.BeamJQ.DirectOrderLawsTest
public import Elixir.BeamJQ.Ordering
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.DirectOrderLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Ordering

private def directPredicate : Term := .function false "Elixir.BeamJQ.Ordering" "direct_key?" 1 #[]
abbrev dispatch (depth : Nat) := Lynx.Dispatcher.ofTable Erlang.program.fun_table depth

theorem direct_keys (depth : Nat) (xs : List Term)
    (ok : ∀ x ∈ xs, «direct_key?/1» x = .ok Term.true) :
    «direct_keys?/1» (dispatch depth) (.list xs) = .ok Term.true := by
  have walk : Erlang.lists.«all_1/2» (dispatch depth) directPredicate (.list xs) = .ok Term.true := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have accepted := ok x (by simp)
      rw [Term.list, Erlang.lists.«all_1/2», directPredicate, dispatch,
        Erlang.program.«Elixir.BeamJQ.Ordering:direct_key?/1».pure,
        «Elixir.BeamJQ.Ordering:direct_key?/1», accepted, Lynx.Except.ok_bind]
      exact ih (fun t ht => ok t (by simp [ht]))
  cases xs <;> exact walk

def arrayResult (xs : List Term) : Term := .tuple #[.atom "ok", .tuple #[.atom "array", .list xs]]

theorem direct_order (depth : Nat) (xs : List Term)
    (ok : ∀ x ∈ xs, «direct_key?/1» x = .ok Term.true) :
    «order/2» (dispatch depth) (.atom "sort") (.list xs) = .ok (arrayResult (Term.sort xs)) ∧
    «order/2» (dispatch depth) (.atom "unique") (.list xs) = .ok (arrayResult (Term.usort xs)) := by
  have keys := direct_keys depth xs ok
  have sorted : Erlang.lists.«sort/1» (.list xs) = .ok (.list (Term.sort xs)) := by
    simp [Erlang.lists.«sort/1»]
  have distinct : Erlang.lists.«usort/1» (.list xs) = .ok (.list (Term.usort xs)) := by
    simp [Erlang.lists.«usort/1»]
  let wrap := fun z : Except Lynx.Exception Term =>
    z >>= fun t => Except.ok (Term.tuple #[.atom "ok", .tuple #[.atom "array", t]])
  cases xs <;> constructor <;> rw [«order/2».eq_def] <;>
    simp only [Term.list] at * <;> simp only [keys] <;>
    first
    | exact congrArg wrap sorted
    | exact congrArg wrap distinct

def strict (x y : Term) := Term.sortLE x y = true ∧ Term.sortLE y x ≠ true

theorem strict_after (x : Term) (xs : List Term) (asc : Term.Ascending (x :: xs)) :
    (x :: Term.usortAfter x xs).Pairwise strict := by
  induction xs generalizing x with
  | nil => simp [Term.usortAfter]
  | cons y ys ih =>
    rw [Term.usortAfter]
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp asc
    split
    · exact ih x (List.pairwise_cons.mpr
        ⟨fun z mz => first z (List.mem_cons_of_mem _ mz), (List.pairwise_cons.mp tail).2⟩)
    · have less : strict x y := by
        have le := first y List.mem_cons_self
        refine ⟨le, ?_⟩
        unfold Term.sortLE at le ⊢
        rw [Term.compare_swap y x]
        cases h : Term.compare (Term.fuel x y) x y <;> simp_all
      have rest := ih y tail
      refine List.pairwise_cons.mpr ⟨?_, rest⟩
      intro z mz
      rcases List.mem_cons.mp mz with rfl | hz
      · exact less
      have yz := (List.pairwise_cons.mp rest).1 z hz
      exact ⟨Term.sortLE_trans _ _ _ less.1 yz.1, fun back => less.2 (Term.sortLE_trans _ _ _ yz.1 back)⟩

def input (tagged : Bool) (items : List Term) : Term :=
  if tagged then .tuple #[.atom "array", .list items] else .list items

private theorem unwrap (depth : Nat) (mode : Term) (tagged : Bool) (xs : List Term) :
    «order/2» (dispatch depth) mode (input tagged xs) =
      «order/2» (dispatch depth) mode (.list xs) := by
  cases tagged with
  | false => rfl
  | true => simp only [input, ↓reduceIte]; rw [«order/2»]

-- Specify the domain independently of the optimizer's predicate.
inductive Direct : Term → Prop
  | integer (n : Int) : Direct (.integer n)
  | binary (bytes : ByteArray) : Direct (.bitstring bytes 0 (Term.Bitstring.valid_aligned _))

private theorem exact_tie {x y : Term} (left : Direct x) (right : Direct y)
    (tie : Term.compare (x.fuel y) x y = .eq) : x = y := by
  apply Term.eq_of_canonical
  · cases left <;> constructor
  · cases right <;> constructor
  cases left <;> cases right
  · simpa using tie
  all_goals
    rw [Term.compare_step] at tie
    rw [Term.compareExact_step]
    exact tie

-- Strict order rules out duplicates. Membership in both directions rules
-- out both dropped keys and invented representatives.
theorem direct_results (depth : Nat) (tagged : Bool) (xs : List Term)
    (valid : ∀ x ∈ xs, Direct x) :
    ∃ sorted distinct : List Term,
      «order/2» (dispatch depth) (.atom "sort") (input tagged xs) = .ok (arrayResult sorted) ∧
      «order/2» (dispatch depth) (.atom "unique") (input tagged xs) = .ok (arrayResult distinct) ∧
      sorted.Perm xs ∧ Term.Ascending sorted ∧ distinct.Pairwise strict ∧
      (∀ x, x ∈ distinct ↔ x ∈ xs) := by
  have accepted : ∀ x ∈ xs, «direct_key?/1» x = .ok Term.true := by
    intro x hx
    cases valid x hx <;> rfl
  simp only [unwrap]
  obtain ⟨sort, unique⟩ := direct_order depth xs accepted
  refine ⟨_, _, sort, unique, Term.sort_perm xs, Term.ascending_sort xs, ?_, ?_⟩
  case refine_2 =>
    intro x
    refine ⟨Term.mem_of_mem_usort, fun member => ?_⟩
    obtain ⟨y, kept, tie⟩ := Term.usort_covers member
    rw [← exact_tie (valid y (Term.mem_of_mem_usort kept)) (valid x member) tie]
    exact kept
  have asc := Term.ascending_sort xs
  unfold Term.usort
  cases h : Term.sort xs with
  | nil => simp
  | cons x ys => rw [h] at asc; exact strict_after x ys asc

private def externalPredicate : Term := .function true "Elixir.BeamJQ.Ordering" "direct_key?" 1 #[]

private theorem accepted_list (depth : Nat) (input : Term)
    (accepted : Erlang.lists.«all_1/2» (dispatch depth) externalPredicate input = .ok Term.true) :
    ∃ xs, input = .list xs ∧ ∀ x ∈ xs, «direct_key?/1» x = .ok Term.true := by
  cases input <;> try contradiction
  case nil => exact ⟨[], rfl, by simp⟩
  case cons head tail =>
    rw [Erlang.lists.«all_1/2», dispatch, externalPredicate,
      Erlang.program.«Elixir.BeamJQ.Ordering:direct_key?/1».pure,
      «Elixir.BeamJQ.Ordering:direct_key?/1»] at accepted
    cases h : «direct_key?/1» head with
    | error e => rw [h] at accepted; contradiction
    | ok flag =>
      rw [h, Lynx.Except.ok_bind] at accepted
      split at accepted <;> try simp [Term.true] at accepted
      obtain ⟨xs, rfl, valid⟩ := accepted_list depth tail accepted
      exact ⟨head :: xs, rfl, List.forall_mem_cons.mpr ⟨h, valid⟩⟩

theorem direct_law (depth : Nat) (term : Term)
    (required : Lynx.apply «direct_sort_and_unique:requires/1» Erlang.program.fun_table depth term =
      .ok Term.true) :
    Lynx.apply «direct_sort_and_unique:ensures/1» Erlang.program.fun_table depth term = .ok Term.true := by
  have accepted : Erlang.lists.«all_1/2» (dispatch depth) externalPredicate term = .ok Term.true := by
    cases term <;> first
    | exact required
    | change Except.error _ = Except.ok _ at required
      contradiction
  obtain ⟨xs, rfl, valid⟩ := accepted_list depth term accepted
  obtain ⟨sort, unique⟩ := direct_order depth xs valid
  have tagged : «order/2» (dispatch depth) (.atom "unique") (.tuple #[.atom "array", .list xs]) =
      .ok (arrayResult (Term.usort xs)) := by
    rw [«order/2»]
    exact unique
  simp only [Lynx.apply, «direct_sort_and_unique:ensures/1», sort, tagged, Lynx.Except.ok_bind,
    Erlang.lists.«sort/1», Erlang.lists.«usort/1», Term.properList?_list]
  exact Erlang.erlang.«=:=/2_self» _

end Elixir.BeamJQ.DirectOrderLawsTest
