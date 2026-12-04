module

public import Elixir.BeamJQ.IEEEPathOrderLawsTest
public import Erlang.program
import all Lynx.Term.FiniteFloat

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Term)
open Erlang.erlang
open Elixir.BeamJQ.PathOrder

private def wrapper (value : Term) : Term := .tuple #[.atom "number", value]

private def entry (number : Term) (tail : List Term := []) : Term :=
  Term.list (wrapper number :: tail)

private def nan : Term := .atom "nan"
private def negInf : Term := .atom "negative_infinity"
private def posInf : Term := .atom "positive_infinity"
private def negFinite : Term := .float ⟨true, 1022, 0⟩
private def posFinite : Term := .float ⟨false, 1023, 2251799813685248⟩

def pathEntry (tagged : Bool) (keys : List Term) : Term :=
  if tagged then .tuple #[.atom "array", Term.list keys] else Term.list keys

theorem before_from_path_elements (left right : List Term) (leftTag rightTag : Bool) (order : Term)
    (compared : Elixir.BeamJQ.Comparison.«compare_arrays/4» (Term.list left) (Term.list right)
      (.integer 1) (.atom "unbounded") = .ok order) :
    «before?/2» (pathEntry leftTag left) (pathEntry rightTag right) = «/=/2» order (.atom "gt") := by
  open Elixir.BeamJQ.Comparison in
  have rank_path (tagged : Bool) (items : List Term) : «rank/1» (pathEntry tagged items) = .ok (.integer 5) := by
    cases tagged <;> cases items <;> rfl
  open Elixir.BeamJQ.Comparison in
  have path_items (tagged : Bool) (items : List Term) : «items/1» (pathEntry tagged items) = .ok (Term.list items) := by
    cases tagged <;> cases items <;> rfl
  unfold «before?/2» Elixir.BeamJQ.Comparison.«compare/2»
  open Elixir.BeamJQ.Comparison in
  have paths :
      «compare/4» (pathEntry leftTag left) (pathEntry rightTag right) (.integer 0) (.atom "unbounded") =
        .ok order := by
    unfold «compare/4»
    simp [rank_path, «/=/2», Term.true, Term.false]
    unfold «same_type/5»
    simp [«shared_container?/3», path_items, «+/2_integers»]
    exact compared
  rw [paths, Lynx.Except.ok_bind]

theorem before_from_elements (left right : List Term) (order : Term)
    (compared : Elixir.BeamJQ.Comparison.«compare_arrays/4» (Term.list left) (Term.list right)
      (.integer 1) (.atom "unbounded") = .ok order) :
    «before?/2» (Term.list left) (Term.list right) = «/=/2» order (.atom "gt") :=
  before_from_path_elements left right false false order compared

theorem before_distinct_path_heads (x y : Term) (xs ys : List Term) (leftTag rightTag : Bool) (o : Term)
    (heads : Elixir.BeamJQ.Comparison.«compare/4» x y (.integer 1) (.atom "unbounded") = .ok o)
    (different : o ≠ .atom "eq") :
    «before?/2» (pathEntry leftTag (x :: xs)) (pathEntry rightTag (y :: ys)) = «/=/2» o (.atom "gt") := by
  apply before_from_path_elements
  unfold Elixir.BeamJQ.Comparison.«compare_arrays/4»
  rw [heads, Lynx.Except.ok_bind]
  split
  · contradiction
  · rfl

theorem before_distinct_heads (x y : Term) (xs ys : List Term) (o : Term)
    (heads : Elixir.BeamJQ.Comparison.«compare/4» x y (.integer 1) (.atom "unbounded") = .ok o)
    (different : o ≠ .atom "eq") :
    «before?/2» (Term.list (x :: xs)) (Term.list (y :: ys)) = «/=/2» o (.atom "gt") :=
  before_distinct_path_heads x y xs ys false false o heads different

private theorem before_wrappers (x y : Term) (xs ys : List Term) (o : Term)
    (numeric : Elixir.BeamJQ.Number.«compare/2» (wrapper x) (wrapper y) = .ok o)
    (different : o ≠ .atom "eq") :
    «before?/2» (entry x xs) (entry y ys) = «/=/2» o (.atom "gt") := by
  apply before_distinct_heads _ _ _ _ o _ different
  open Elixir.BeamJQ.Comparison in
  have rank_number (value : Term) : «rank/1» (wrapper value) = .ok (.integer 3) := by rfl
  unfold Elixir.BeamJQ.Comparison.«compare/4»
  simp [rank_number, «/=/2», Term.true, Term.false]
  simpa [Elixir.BeamJQ.Comparison.«same_type/5»] using numeric

private theorem fallback (depth : Nat) (x : Term) (xs : List Term) (rest : Term)
    (wrapped : «ordered_value?/1» (wrapper x) = .ok Term.false) :
    «sort/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (.cons (entry x xs) rest) =
    «sort_unordered/1» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (.cons (entry x xs) rest) := by
  have head : «ordered_value?/1» (entry x xs) = .ok Term.false := by
    unfold «ordered_value?/1»
    change «ordered_values?/1» (.cons (wrapper x) (Term.list xs)) = _
    unfold «ordered_values?/1»
    rw [wrapped]
    rfl
  have batch : «ordered_values?/1» (.cons (entry x xs) rest) = .ok Term.false := by
    unfold «ordered_values?/1»
    rw [head]
    rfl
  unfold «sort/1»
  rw [batch]
  rfl

private theorem double_ieee (value : Term) (notInteger : «is_integer/1» value = .ok Term.false) :
    Elixir.BeamJQ.Number.«double/1» (wrapper value) = .ok value := by
  unfold wrapper Elixir.BeamJQ.Number.«double/1»
  cases value <;> (first | rfl | simp [«is_integer/1», Term.false, Term.true] at notInteger)

private theorem compare_wrapped (x y : Term)
    (xDouble : Elixir.BeamJQ.Number.«double/1» (wrapper x) = .ok x)
    (yDouble : Elixir.BeamJQ.Number.«double/1» (wrapper y) = .ok y) :
    Elixir.BeamJQ.Number.«compare/2» (wrapper x) (wrapper y) =
      Elixir.BeamJQ.Number.«order/2» x y := by
  unfold Elixir.BeamJQ.Number.«compare/2»
  change (do
    let left ← Elixir.BeamJQ.Number.«double/1» (wrapper x)
    let right ← Elixir.BeamJQ.Number.«double/1» (wrapper y)
    Elixir.BeamJQ.Number.«order/2» left right) = _
  rw [xDouble, Lynx.Except.ok_bind, yDouble, Lynx.Except.ok_bind]

private theorem before_lt (x y : Term) (xs ys : List Term)
    (numeric : Elixir.BeamJQ.Number.«order/2» x y = .ok (.atom "lt"))
    (xType : «is_integer/1» x = .ok Term.false := by rfl)
    (yType : «is_integer/1» y = .ok Term.false := by rfl) :
    «before?/2» (entry x xs) (entry y ys) = .ok Term.true := by
  rw [before_wrappers x y xs ys (.atom "lt")
    ((compare_wrapped x y (double_ieee x xType) (double_ieee y yType)).trans numeric)
    (by intro equal; injection equal with same; contradiction)]
  rfl

private theorem before_gt (x y : Term) (xs ys : List Term)
    (numeric : Elixir.BeamJQ.Number.«order/2» x y = .ok (.atom "gt"))
    (xType : «is_integer/1» x = .ok Term.false := by rfl)
    (yType : «is_integer/1» y = .ok Term.false := by rfl) :
    «before?/2» (entry x xs) (entry y ys) = .ok Term.false := by
  rw [before_wrappers x y xs ys (.atom "gt")
    ((compare_wrapped x y (double_ieee x xType) (double_ieee y yType)).trans numeric)
    (by intro equal; injection equal with same; contradiction)]
  rfl

theorem orders_ieee_paths (depth : Nat) (first second : Term) :
    Lynx.apply «orders_ieee_paths:ensures/2» Erlang.program.fun_table depth first second =
      .ok Term.true := by
  let dispatch := Lynx.Dispatcher.ofTable Erlang.program.fun_table depth
  let input := Term.list
    [entry posInf, entry nan [first], entry posFinite,
      entry nan [second], entry negInf, entry negFinite]
  let expected := Term.list
    [entry nan [first], entry nan [second], entry negInf,
      entry negFinite, entry posFinite, entry posInf]
  have compare_nan_nan (xs ys : List Term) :
      «before?/2» (entry nan xs) (entry nan ys) = .ok Term.true :=
    before_lt nan nan xs ys (by rfl)
  have compare_nan_fin (xs : List Term) :
      «before?/2» (entry nan xs) (entry posFinite) = .ok Term.true :=
    before_lt nan posFinite xs [] (by rfl)
  have compare_nan_neg_fin (xs : List Term) :
      «before?/2» (entry nan xs) (entry negFinite) = .ok Term.true :=
    before_lt nan negFinite xs [] (by rfl)
  have compare_nan_inf (xs : List Term) :
      «before?/2» (entry nan xs) (entry negInf) = .ok Term.true :=
    before_lt nan negInf xs [] (by rfl)
  have compare_inf_nan (ys : List Term) :
      «before?/2» (entry posInf) (entry nan ys) = .ok Term.false :=
    before_gt posInf nan [] ys (by rfl)
  have compare_fin_nan (ys : List Term) :
      «before?/2» (entry posFinite) (entry nan ys) = .ok Term.false :=
    before_gt posFinite nan [] ys (by rfl)
  have compare_inf_fin :
      «before?/2» (entry posInf) (entry posFinite) = .ok Term.false :=
    before_gt posInf posFinite [] [] (by rfl)
  have compare_fin_inf :
      «before?/2» (entry posFinite) (entry negInf) = .ok Term.false :=
    before_gt posFinite negInf [] [] (by rfl)
  have compare_pos_neg :
      «before?/2» (entry posFinite) (entry negFinite) = .ok Term.false :=
    before_gt posFinite negFinite [] [] (by
      have comparison : Term.compare (posFinite.fuel negFinite) posFinite negFinite = .gt := by
        rw [Term.compare_step]
        decide +kernel
      have unequal : «==/2» posFinite negFinite = .ok Term.false := by
        rw [«==/2», Term.equal_eq_decide, comparison]
        rfl
      have greater : «</2» posFinite negFinite = .ok Term.false := by
        rw [«</2», comparison]
        rfl
      unfold Elixir.BeamJQ.Number.«order/2»
      change Lynx.Except.guard («==/2» posFinite negFinite) _
        (fun _ => Lynx.Except.guard («</2» posFinite negFinite) _ _) = _
      rw [unequal, greater]
      rfl)
  have compare_negative :
      «before?/2» (entry negInf) (entry negFinite) = .ok Term.true :=
    before_lt negInf negFinite [] [] (by rfl)
  change («sort/1» dispatch input >>= fun output => «=:=/2» output expected) = _
  have sorted : «sort/1» dispatch input = .ok expected := by
    change «sort/1» dispatch (.cons (entry posInf) _) = _
    have nonordered : «ordered_value?/1» (wrapper posInf) = .ok Term.false := by
      unfold wrapper «ordered_value?/1»
      rfl
    rw [fallback depth posInf [] _ nonordered]
    change Erlang.lists.«sort/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth)
      (.function false "Elixir.BeamJQ.PathOrder" "before?" 2 #[]) input = _
    open Erlang.lists in
    simp only [input, Term.list, «sort/2», «fsplit_2/6», «fsplit_2_1/7»,
      «fmergel/4», «rfmergel/4», «fmerge2_1/5», «fmerge2_2/5»,
      «rfmerge2_1/5», «rfmerge2_2/5», «reverse/2»,
      Erlang.program.«Elixir.BeamJQ.PathOrder:before?/2».pure,
      compare_inf_nan, compare_fin_nan, compare_nan_fin, compare_nan_nan,
      compare_nan_inf, compare_nan_neg_fin, compare_inf_fin, compare_fin_inf,
      compare_pos_neg, compare_negative, Lynx.Except.ok_bind, Term.false, Term.true]
    rfl
  rw [sorted, Lynx.Except.ok_bind]
  simp [«=:=/2»]

end Elixir.BeamJQ.IEEEPathOrderLawsTest
