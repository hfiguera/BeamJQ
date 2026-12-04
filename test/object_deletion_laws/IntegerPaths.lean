module

public import MergeOrder
import all Init.Data.List.Sort.Basic

@[expose] public section

namespace Elixir.BeamJQ.ObjectDeletionLawsTest

open Lynx (Term Exception)
open Erlang.erlang
open Elixir.BeamJQ.PathOrder
open Elixir.BeamJQ.Comparison

def ints (path : List Int) : Term := Term.list (path.map Term.integer)

def encodedArray (path : Term) : Term := .tuple #[.atom "array", path]

def orderTerm (o : Ordering) : Term :=
  match o with
  | .lt => .atom "lt"
  | .eq => .atom "eq"
  | .gt => .atom "gt"

private theorem number_order (a b : Int) :
    Elixir.BeamJQ.Number.«compare/2» (.integer a) (.integer b) = .ok (orderTerm (compare a b)) := by
  unfold Elixir.BeamJQ.Number.«compare/2»
  simp [«is_integer/1», Term.true]
  unfold Elixir.BeamJQ.Number.«order/2»
  have ltEq : «</2» (.integer a) (.integer b) = .ok (if a < b then Term.true else Term.false) :=
    «</2_integers» _ _
  by_cases equal : a = b
  · subst b
    simp [orderTerm]
  · by_cases lower : a < b
    · simp [«==/2_integers», equal, ltEq, lower, Term.false, Term.true, orderTerm, Int.compare_eq_lt.mpr lower]
    · have greater : b < a := by omega
      simp [«==/2_integers», equal, ltEq, lower, Term.false, orderTerm, Int.compare_eq_gt.mpr greater]

private theorem compare_int (a b depth : Int) :
    «compare/4» (.integer a) (.integer b) (.integer depth) (.atom "unbounded") = .ok (orderTerm (compare a b)) := by
  have rank_int (n : Int) : «rank/1» (.integer n) = .ok (.integer 3) := by
    unfold «rank/1»
    simp [«is_number/1», Term.true]
  unfold «compare/4»
  simp [rank_int, «/=/2», Term.false, Term.true]
  unfold «same_type/5»
  exact number_order a b

theorem path_compare (a b : List Int) (depth : Int) :
    «compare_arrays/4» (ints a) (ints b) (.integer depth) (.atom "unbounded") =
      .ok (orderTerm (List.compareLex compare a b)) := by
  induction a generalizing b with
  | nil =>
    cases b <;> unfold «compare_arrays/4» <;> rfl
  | cons x left ih =>
    cases b with
    | nil => unfold «compare_arrays/4»; rfl
    | cons y right =>
      change «compare_arrays/4» (.cons (.integer x) (ints left)) (.cons (.integer y) (ints right))
        (.integer depth) (.atom "unbounded") = _
      unfold «compare_arrays/4»
      rw [compare_int, Lynx.Except.ok_bind]
      cases computed : compare x y <;> simp [computed, ih, orderTerm, List.compareLex]

private theorem rank_paths (path : List Int) (tagged : Bool) :
    «rank/1» (if tagged then encodedArray (ints path) else ints path) = .ok (.integer 5) := by
  cases tagged <;> cases path <;>
    simp [«rank/1», ints, encodedArray, «is_list/1», «is_tuple/1», «is_number/1», «tuple_size/1»,
      «element/2», «==/2», Term.equal_eq_decide, Term.true, Term.false]

def entry (pair : Bool × List Int) : Term :=
  if pair.1 then encodedArray (ints pair.2) else ints pair.2

private theorem entry_items (data : Bool × List Int) :
    Elixir.BeamJQ.Comparison.«items/1» (entry data) = .ok (ints data.2) := by
  rcases data with ⟨tag, path⟩
  cases tag <;> cases path <;> unfold Elixir.BeamJQ.Comparison.«items/1» entry encodedArray ints <;> rfl

private theorem compare_entry (left right : Bool × List Int) :
    «compare/2» (entry left) (entry right) = .ok (orderTerm (List.compareLex compare left.2 right.2)) := by
  have first : «rank/1» (entry left) = .ok (.integer 5) := rank_paths left.2 left.1
  have second : «rank/1» (entry right) = .ok (.integer 5) := rank_paths right.2 right.1
  unfold «compare/2» «compare/4»
  simp [first, second, «/=/2», Term.true, Term.false]
  unfold «same_type/5»
  simp [«shared_container?/3», entry_items, «+/2_integers», path_compare]

theorem integer_before (a b : Bool × List Int) :
    «before?/2» (entry a) (entry b) = .ok (sortFlag ((List.compareLex compare a.2 b.2).isLE)) := by
  unfold «before?/2»
  rw [compare_entry, Lynx.Except.ok_bind]
  cases List.compareLex compare a.2 b.2 <;> rfl

private theorem eligible_ints (path : List Int) : «ordered_values?/1» (ints path) = .ok Term.true := by
  induction path with
  | nil => unfold «ordered_values?/1»; rfl
  | cons first rest ih =>
    change «ordered_values?/1» (.cons (.integer first) (ints rest)) = _
    unfold «ordered_values?/1»
    have qualifies : «ordered_value?/1» (.integer first) = .ok Term.true := by
      unfold «ordered_value?/1»
      simp [«is_list/1», «is_number/1», Term.true, Term.false]
    simp [qualifies, ih, Term.true]

theorem eligible_integer_paths (paths : List (Bool × List Int)) :
    «ordered_values?/1» (encoded entry paths) = .ok Term.true := by
  induction paths with
  | nil => unfold «ordered_values?/1»; rfl
  | cons path rest ih =>
    rw [encoded_cons]
    unfold «ordered_values?/1»
    have qualifies : «ordered_value?/1» (entry path) = .ok Term.true := by
      rcases path with ⟨tag, fields⟩
      cases tag <;> cases fields <;>
        simp [entry, encodedArray, «ordered_value?/1», ints, «is_list/1», Term.true]
      all_goals first
        | exact eligible_ints []
        | (rename_i head tail; exact eligible_ints (head :: tail))
    simp [qualifies, ih, Term.true]

def lex (left right : Bool × List Int) : Bool :=
  (List.compareLex compare left.2 right.2).isLE

private theorem lex_trans (a b c : Bool × List Int) : lex a b → lex b c → lex a c :=
  Std.TransCmp.isLE_trans (cmp := List.compareLex (compare : Int → Int → Ordering))

private theorem lex_total (a b : Bool × List Int) : lex a b || lex b a := by
  unfold lex
  rw [← Std.OrientedCmp.isGE_eq_isLE (cmp := List.compareLex (compare : Int → Int → Ordering))]
  cases List.compareLex compare b.2 a.2 <;> rfl

theorem integer_sort_correct (input : List (Bool × List Int)) :
    «sort/1» (encoded entry input) =
      .ok (encoded entry (mergeAll lex (input.map fun item => [item]))) := by
  obtain ⟨output, evaluated, _, _, _, rfl⟩ :=
    sort_paths_correct entry lex lex_trans lex_total input (eligible_integer_paths input)
      (fun a _ b _ => integer_before a b)
  exact evaluated

theorem sorts_signed_law (value : Term)
    (required : «sorts_unsigned_and_signed_paths:requires/1» value = .ok Term.true) :
    «sorts_unsigned_and_signed_paths:ensures/1» value = .ok Term.true := by
  unfold «sorts_unsigned_and_signed_paths:requires/1» at required
  cases value <;> simp [«is_integer/1», Term.true] at required
  rename_i value
  let input : List (Bool × List Int) :=
    [(false, [0, value]), (true, [0]), (false, [1, value]), (false, [0]), (false, [-1, value])]
  let expected : List (Bool × List Int) :=
    [(false, [-1, value]), (true, [0]), (false, [0]), (false, [0, value]), (false, [1, value])]
  have model : mergeAll lex (input.map fun item => [item]) = expected := by
    simp [input, expected, mergeAll, mergePairs, lex, List.compareLex, Int.compare_eq_ite_lt]
  unfold «sorts_unsigned_and_signed_paths:ensures/1»
  change (do let actual ← «sort/1» (encoded entry input); «=:=/2» actual (encoded entry expected)) = .ok Term.true
  rw [integer_sort_correct, model, Lynx.Except.ok_bind]
  simp [«=:=/2»]

end Elixir.BeamJQ.ObjectDeletionLawsTest
