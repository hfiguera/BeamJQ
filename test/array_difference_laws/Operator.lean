module

public import Difference
public import Elixir.BeamJQ.ArrayDifferenceLawsTest

@[expose] public section

namespace Elixir.BeamJQ.ArrayDifferenceLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Operators

def array (tagged : Bool) (xs : List Term) : Term :=
  if tagged then .tuple #[.atom "array", .list xs] else .list xs

theorem subtraction (depth : Nat) (xs ys : List Term) (a b : Bool)
    (left : AllDirect xs) (right : AllDirect ys) :
    «binary/3» (dispatch (depth + 1)) (.atom "subtract") (array a xs) (array b ys) =
      .ok (result (xs.filter (fun x => !excluded ys x))) := by
  have run := difference depth xs ys left right
  cases a <;> cases b <;> cases xs <;> cases ys <;> exact run

theorem duplicate_law (depth : Nat) (i : Int) :
    Lynx.apply «duplicate_exclusions_match_singleton:ensures/1» Erlang.program.fun_table (depth + 1)
      (.integer i) = .ok Term.true := by
  let xs := [Term.false, .integer i, .integer i, Term.false]
  let ys := [Term.integer i, .integer i]
  let zs := [Term.integer i]
  have left : AllDirect xs := by
    simp [AllDirect, xs, Direct.integer]
    exact .no
  have right : AllDirect ys := by simp [ys, AllDirect, Direct.integer]
  have other : AllDirect zs := by simp [zs, AllDirect, Direct.integer]
  have same := same_exclusions depth xs ys zs left right other (by simp [ys, zs])
  rw [difference depth xs ys left right, difference depth xs zs left other] at same
  unfold Lynx.apply «duplicate_exclusions_match_singleton:ensures/1»
  change («binary/3» (dispatch (depth + 1)) (.atom "subtract") (array true xs) (array false ys) >>=
    fun x => «binary/3» (dispatch (depth + 1)) (.atom "subtract") (array false xs) (array true zs) >>=
      fun y => Erlang.erlang.«=:=/2» x y) = _
  rw [subtraction _ _ _ _ _ left right, same, Lynx.Except.ok_bind,
    subtraction _ _ _ _ _ left other, Lynx.Except.ok_bind, Erlang.erlang.«=:=/2_self»]

end Elixir.BeamJQ.ArrayDifferenceLawsTest
