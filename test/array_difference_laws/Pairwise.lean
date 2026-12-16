module

public import Separation
public import IntegerComparison
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.ArrayDifferenceLawsTest

open Lynx (Term)
open Elixir.BeamJQ.ArrayDifference Elixir.BeamJQ.Comparison
open Elixir.BeamJQ.IntegerComparison

def flag (value : Bool) : Term := if value then Term.true else Term.false

-- On the direct domain, jq's bounded equality coincides with the exact
-- equality used by the exclusion map. This excludes rounded numbers.
theorem direct_equality {x y : Term} (dx : Direct x) (dy : Direct y) :
    «equal_bounded/2» x y = .ok (flag (Term.equalExact (x.fuel y) x y)) := by
  unfold «equal_bounded/2»
  rw [«compare/4».eq_def]
  cases dx <;> cases dy <;> try rfl
  case integer.integer a b =>
    change («same_type/5» (.integer 3) (.integer a) (.integer b) _ _ >>= _) = _
    rw [«same_type/5».eq_def]
    change (Elixir.BeamJQ.Number.«compare/2» _ _ >>= _) = _
    rw [compare_integers, Lynx.Except.ok_bind]
    by_cases lt : a < b
    · have ne : a ≠ b := by omega
      simp [integerOrder, flag, lt, ne] <;> rfl
    by_cases gt : a > b
    · have ne : a ≠ b := by omega
      simp [integerOrder, flag, lt, gt, ne] <;> rfl
    obtain rfl : a = b := by omega
    simp [integerOrder, flag] <;> rfl

  case binary.binary a b =>
    change («same_type/5» (.integer 4) _ _ _ _ >>= _) = _
    rw [«same_type/5».eq_def]
    by_cases same : a = b
    · subst b
      simp [«order/2», flag, Term.true]
    have different := Ne.symm same
    simp [«order/2», Erlang.erlang.«=:=/2», Term.binary_compareExact_eq, flag,
      same, different, Term.false, Erlang.erlang.«</2»]
    split <;> rfl

  all_goals
    change («same_type/5» _ _ _ _ _ >>= _) = _
    rw [«same_type/5».eq_def]
    rfl

abbrev dispatch (depth : Nat) := Lynx.Dispatcher.ofTable Erlang.program.fun_table depth

private def matchFun (key : Term) : Term :=
  .function false "Elixir.BeamJQ.ArrayDifference" "-member?/2-fun-0-" 1 #[key]

private theorem member (depth : Nat) (key : Term) (ys : List Term)
    (valid : Direct key) (right : AllDirect ys) :
    «member?/2» (dispatch depth) key (.list ys) = .ok (flag (excluded ys key)) := by
  have scan : Elixir.Enum.«predicate_list/3» (dispatch depth) (.list ys) Term.false (matchFun key) =
      .ok (flag (excluded ys key)) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have test := direct_equality valid (right y List.mem_cons_self)
      have rest := ih (fun z hz => right z (List.mem_cons_of_mem _ hz))
      rw [Term.list, Elixir.Enum.«predicate_list/3», matchFun, dispatch,
        Erlang.program.«Elixir.BeamJQ.ArrayDifference:-member?/2-fun-0-/1».pure,
        «-member?/2-fun-0-/2», test, Lynx.Except.ok_bind]
      unfold excluded
      rw [List.any_cons]
      cases Term.equalExact (key.fuel y) key y
      · exact rest
      · rfl
  cases ys <;> exact scan

private def excludedBy (ys : List Term) : Term :=
  .function false "Elixir.BeamJQ.ArrayDifference" "-run/2-fun-0-" 1 #[.list ys]

theorem pairwise (depth : Nat) (xs ys : List Term) (left : AllDirect xs) (right : AllDirect ys) :
    Elixir.Enum.«reject/2» (dispatch (depth + 1)) (.list xs)
      (.function false "Elixir.BeamJQ.ArrayDifference" "-run/2-fun-0-" 1 #[.list ys]) =
      .ok (.list (xs.filter (fun x => !excluded ys x))) := by
  have scan : Elixir.Enum.«reject_list/2» (dispatch (depth + 1)) (.list xs) (excludedBy ys) =
      .ok (.list (xs.filter (fun x => !excluded ys x))) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have call : (dispatch (depth + 1)).pure (excludedBy ys) #[x] = .ok (flag (excluded ys x)) := by
        rw [dispatch, excludedBy, Erlang.program.«Elixir.BeamJQ.ArrayDifference:-run/2-fun-0-/1».pure,
          «-run/2-fun-0-/2»]
        exact member depth x ys (left x List.mem_cons_self) right
      have rest := ih (fun z hz => left z (List.mem_cons_of_mem _ hz))
      rw [Term.list, Elixir.Enum.«reject_list/2», call, Lynx.Except.ok_bind]
      cases h : excluded ys x <;> simp [h, flag, Term.true, Term.false, Term.isMember, rest]
  cases xs <;> exact scan

end Elixir.BeamJQ.ArrayDifferenceLawsTest
