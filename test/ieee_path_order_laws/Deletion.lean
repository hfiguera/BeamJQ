module

public import Order
import all Lynx.Term.FiniteFloat

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Dispatcher Term)
open Erlang.erlang
open Elixir.BeamJQ.Path

private def special (atom : String) : Term := .tuple #[.atom "number", .atom atom]
private def nan : Term := special "nan"
private def negInf : Term := special "negative_infinity"
private def posInf : Term := special "positive_infinity"
private def array (items : Term) : Term := .tuple #[.atom "array", items]
private def arr (values : List Term) : Term := array (Term.list values)
private def paths (batch : List (List Term)) : Term := Term.list (batch.map Term.list)
private def ok (value : Term) : Term := .tuple #[.atom "ok", value]
private def deleted (output : Term) : Term := .tuple #[.atom "ok", output, Term.true]

private def sliceKey (first last : Term) : Term :=
  match «slice_key/2» first last with
  | .ok key => key
  | .error _ => .nil

private theorem make_slice_key (first last : Term) :
    «slice_key/2» first last = .ok (sliceKey first last) := by rfl

private theorem delete_via_fallback (dispatch : Dispatcher) (root batch sorted output : Term)
    (prepared : Elixir.BeamJQ.ObjectDeletion.«prepare/2» batch (.integer 10000) = .ok (.atom "fallback"))
    (ordered : Elixir.BeamJQ.PathOrder.«sort/1» dispatch batch = .ok sorted)
    (removed : «delete_sorted/2» root sorted = .ok output) :
    «delete/2» dispatch root (array batch) = .ok output := by
  unfold «delete/2» array
  change (Elixir.BeamJQ.ObjectDeletion.«prepare/2» batch (.integer 10000) >>= _) = _
  rw [prepared, Lynx.Except.ok_bind]
  change «delete_mixed/2» dispatch root batch = _
  unfold «delete_mixed/2»
  rw [ordered, Lynx.Except.ok_bind, removed]

private theorem run_validated (root output : Term) (batch : List (List Term))
    (validated : «validate_paths/2» (paths batch) .nil = .ok (ok (paths batch)))
    (result : «traverse_deletion/2» root (paths batch) = .ok output) :
    «delete_sorted/2» root (paths batch) = .ok output := by
  unfold «delete_sorted/2»
  rw [validated, Lynx.Except.ok_bind]
  exact result

private theorem removes_terminal (rootItems : Term) (selector output : Term)
    (removed : «delete_keys/2» (array rootItems) (Term.list [selector]) = .ok (ok output)) :
    «traverse_deletion/2» (array rootItems) (paths [[selector]]) = .ok (deleted output) := by
  simp only [paths, List.map_cons, List.map_nil, Term.list, «traverse_deletion/2», «delete_groups/4»,
    «take_deletion_group/3», Erlang.lists.«reverse/2», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  rw [removed]
  rfl

private theorem edits_array_child (root selector index original edited output : Term)
    (read : «access/2» root selector = .ok (ok (array original)))
    (removed : «delete_keys/2» (array original) (Term.list [index]) = .ok (ok edited))
    (write : «put/3» root selector edited = .ok (ok output)) :
    «delete_child/3» root selector (paths [[index]]) = .ok (deleted output) := by
  unfold «delete_child/3»
  rw [read, Lynx.Except.ok_bind]
  change («traverse_deletion/2» (array original) (paths [[index]]) >>= _) = _
  rw [removes_terminal original index edited removed, Lynx.Except.ok_bind]
  change («put/3» root selector edited >>= _) = _
  rw [write]
  rfl

private theorem full_slice_range (first last : Term)
    (lower : «slice_bound/3» first (.integer 4) (.integer 0) = .ok (ok (.integer 0)))
    (upper : «slice_bound/3» last (.integer 4) (.integer 4) = .ok (ok (.integer 4))) :
    «slice_range/2» (.integer 4) (sliceKey first last) =
      .ok (.tuple #[.atom "ok", .integer 0, .integer 4]) := by
  unfold «slice_range/2»
  have fields : ∃ data,
      Elixir.BeamJQ.Object.«fields/1» (sliceKey first last) = .ok data ∧
      Term.getMapKeys
        [.bitstring ⟨#[101, 110, 100]⟩ 0 (by decide),
         .bitstring ⟨#[115, 116, 97, 114, 116]⟩ 0 (by decide)] data = [last, first] := ⟨_, rfl, rfl⟩
  obtain ⟨data, read, keys⟩ := fields
  rw [read, Lynx.Except.ok_bind]
  simp only [keys, lower, upper, Lynx.Except.ok_bind, ok]
  rfl

private theorem full_bound_slice :
    «slice_range/2» (.integer 4) (sliceKey negInf nan) =
      .ok (.tuple #[.atom "ok", .integer 0, .integer 4]) := by
  apply full_slice_range
  · unfold «slice_bound/3» negInf special
    simp only [Elixir.BeamJQ.Number.«double/1»]
    rfl
  · unfold «slice_bound/3» nan special
    simp only [Elixir.BeamJQ.Number.«double/1»]
    rfl

private theorem nested_bound_slice :
    «slice_range/2» (.integer 4) (sliceKey nan posInf) =
      .ok (.tuple #[.atom "ok", .integer 0, .integer 4]) := by
  apply full_slice_range
  · unfold «slice_bound/3» nan special
    simp only [Elixir.BeamJQ.Number.«double/1»]
    rfl
  · unfold «slice_bound/3» posInf special
    simp only [Elixir.BeamJQ.Number.«double/1»]
    rfl

private theorem wrapped_key (name : String) :
    Elixir.BeamJQ.PathOrder.«ordered_value?/1» (special name) = .ok Term.false := by
  unfold Elixir.BeamJQ.PathOrder.«ordered_value?/1» special
  rfl

private theorem wrapped_slice (first last : String) :
    Elixir.BeamJQ.PathOrder.«ordered_value?/1» (sliceKey (special first) (special last)) =
      .ok Term.false := by
  open Elixir.BeamJQ.PathOrder in
  unfold «ordered_value?/1»
  change (do
    let fields ← Elixir.BeamJQ.Object.«fields/1» (sliceKey (special first) (special last))
    let values ← Erlang.maps.«values/1» fields
    Elixir.BeamJQ.PathOrder.«ordered_values?/1» values) = _
  let endKey := Term.bitstring ⟨#[101, 110, 100]⟩ 0 (by decide)
  let startKey := Term.bitstring ⟨#[115, 116, 97, 114, 116]⟩ 0 (by decide)
  let entries := [(endKey, special last), (startKey, special first)]
  have read : Elixir.BeamJQ.Object.«fields/1» (sliceKey (special first) (special last)) =
      .ok (.map entries) := by rfl
  rw [read, Lynx.Except.ok_bind, Erlang.maps.«values/1», Lynx.Except.ok_bind]
  cases enumeration : Term.mapEntries entries with
  | nil =>
    have found := Term.mapLookup_mapEntries entries endKey
    rw [enumeration] at found
    have hit : Term.mapLookup entries endKey = some (special last) := by rfl
    rw [hit] at found
    contradiction
  | cons head tail =>
    have member : head ∈ entries := Term.mem_of_mem_mapEntries (by rw [enumeration]; simp)
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;>
      simp [Elixir.BeamJQ.PathOrder.«ordered_values?/1», Term.list, wrapped_key, Term.false]

private theorem index_conversion (n : Int) (bits : Nat)
    (encoded : (Float.Model.ofInt n).toBits.toNat = bits)
    (finite : bits / 2 ^ 52 % 2048 < 2047) :
    Term.FiniteFloat.ofInt n = some
      ⟨bits / 2 ^ 63 != 0, ⟨bits / 2 ^ 52 % 2048, finite⟩,
        ⟨bits % 2 ^ 52, Nat.mod_lt _ (by decide)⟩⟩ := by
  unfold Term.FiniteFloat.ofInt
  dsimp only
  split
  · simp only [encoded]
  · rename_i impossible
    exact (impossible (by simpa only [encoded] using finite)).elim

private theorem double_index (n : Int) (f : Term.FiniteFloat)
    (above : Term.compare (Term.fuel (.integer n) (.float ⟨true, 2046, 4503599627370495⟩))
      (.integer n) (.float ⟨true, 2046, 4503599627370495⟩) = .gt)
    (below : Term.compare (Term.fuel (.integer n) (.float ⟨false, 2046, 4503599627370495⟩))
      (.integer n) (.float ⟨false, 2046, 4503599627370495⟩) = .lt)
    (converted : Term.FiniteFloat.ofInt n = some f) :
    Elixir.BeamJQ.Number.«double/1» (.integer n) = .ok (.float f) := by
  unfold Elixir.BeamJQ.Number.«double/1»
  simp [Term.isMember, «>/2», «</2», Term.false, above, below, «float/1», converted]

private theorem double_neg_one :
    Elixir.BeamJQ.Number.«double/1» (.integer (-1)) = .ok (.float ⟨true, 1023, 0⟩) := by
  apply double_index
  · rw [Term.compare_step]; decide +kernel
  · rw [Term.compare_step]; decide +kernel
  · exact index_conversion (-1) 13830554455654793216 (by decide +kernel) (by decide +kernel)

private theorem double_zero :
    Elixir.BeamJQ.Number.«double/1» (.integer 0) = .ok (.float ⟨false, 0, 0⟩) := by
  apply double_index
  · rw [Term.compare_step]; decide +kernel
  · rw [Term.compare_step]; decide +kernel
  · exact index_conversion 0 0 (by decide +kernel) (by decide +kernel)

private theorem double_one :
    Elixir.BeamJQ.Number.«double/1» (.integer 1) = .ok (.float ⟨false, 1023, 0⟩) := by
  apply double_index
  · rw [Term.compare_step]; decide +kernel
  · rw [Term.compare_step]; decide +kernel
  · exact index_conversion 1 4607182418800017408 (by decide +kernel) (by decide +kernel)

private theorem double_two :
    Elixir.BeamJQ.Number.«double/1» (.integer 2) = .ok (.float ⟨false, 1024, 0⟩) := by
  apply double_index
  · rw [Term.compare_step]; decide +kernel
  · rw [Term.compare_step]; decide +kernel
  · exact index_conversion 2 4611686018427387904 (by decide +kernel) (by decide +kernel)

private theorem double_special (atom : String) :
    Elixir.BeamJQ.Number.«double/1» (special atom) = .ok (.atom atom) := by
  unfold Elixir.BeamJQ.Number.«double/1» special
  rfl

private theorem numeric_key_compare (x y depth : Term)
    (xRank : Elixir.BeamJQ.Comparison.«rank/1» x = .ok (.integer 3))
    (yRank : Elixir.BeamJQ.Comparison.«rank/1» y = .ok (.integer 3)) :
    Elixir.BeamJQ.Comparison.«compare/4» x y depth (.atom "unbounded") =
      Elixir.BeamJQ.Number.«compare/2» x y := by
  open Elixir.BeamJQ.Comparison in
  unfold «compare/4»
  simp [xRank, yRank, «/=/2», Term.true, Term.false]
  unfold Elixir.BeamJQ.Comparison.«same_type/5»
  rfl

private theorem compare_integer (x y : Int) :
    Elixir.BeamJQ.Number.«compare/2» (.integer x) (.integer y) =
      .ok (.atom (if x = y then "eq" else if x < y then "lt" else "gt")) := by
  unfold Elixir.BeamJQ.Number.«compare/2»
  change Elixir.BeamJQ.Number.«order/2» (.integer x) (.integer y) = _
  unfold Elixir.BeamJQ.Number.«order/2»
  simp [«==/2_integers», «</2_integers», Term.true, Term.false]
  by_cases same : x = y <;> by_cases before : x < y <;> simp [same, before]

private theorem rank_integer (n : Int) :
    Elixir.BeamJQ.Comparison.«rank/1» (.integer n) = .ok (.integer 3) := by rfl

private theorem rank_special (name : String) :
    Elixir.BeamJQ.Comparison.«rank/1» (special name) = .ok (.integer 3) := by rfl

private theorem compare_special_int (name : String) (n : Int) (f : Term.FiniteFloat)
    (converted : Elixir.BeamJQ.Number.«double/1» (.integer n) = .ok (.float f)) :
    Elixir.BeamJQ.Number.«compare/2» (special name) (.integer n) =
      Elixir.BeamJQ.Number.«order/2» (.atom name) (.float f) := by
  unfold Elixir.BeamJQ.Number.«compare/2»
  change (Elixir.BeamJQ.Number.«double/1» (special name) >>= _) = _
  rw [double_special, Lynx.Except.ok_bind, converted, Lynx.Except.ok_bind]

private theorem compare_int_special (n : Int) (name : String) (f : Term.FiniteFloat)
    (converted : Elixir.BeamJQ.Number.«double/1» (.integer n) = .ok (.float f)) :
    Elixir.BeamJQ.Number.«compare/2» (.integer n) (special name) =
      Elixir.BeamJQ.Number.«order/2» (.float f) (.atom name) := by
  unfold Elixir.BeamJQ.Number.«compare/2»
  change (Elixir.BeamJQ.Number.«double/1» (.integer n) >>= _) = _
  rw [converted, Lynx.Except.ok_bind]
  change (Elixir.BeamJQ.Number.«double/1» (special name) >>= _) = _
  rw [double_special, Lynx.Except.ok_bind]

private theorem compare_special_pair (x y : String) :
    Elixir.BeamJQ.Number.«compare/2» (special x) (special y) =
      Elixir.BeamJQ.Number.«order/2» (.atom x) (.atom y) := by
  unfold Elixir.BeamJQ.Number.«compare/2»
  change (do
    let left ← Elixir.BeamJQ.Number.«double/1» (special x)
    let right ← Elixir.BeamJQ.Number.«double/1» (special y)
    Elixir.BeamJQ.Number.«order/2» left right) = _
  rw [double_special, Lynx.Except.ok_bind, double_special, Lynx.Except.ok_bind]

private theorem numeric_ints (x y : Int) (depth : Term) :
    Elixir.BeamJQ.Comparison.«compare/4» (.integer x) (.integer y) depth (.atom "unbounded") =
      .ok (.atom (if x = y then "eq" else if x < y then "lt" else "gt")) :=
  (numeric_key_compare _ _ _ (rank_integer x) (rank_integer y)).trans (compare_integer x y)

private theorem numeric_wrap_int (name : String) (n : Int) (depth : Term)
    {value : Term.FiniteFloat}
    (converted : Elixir.BeamJQ.Number.«double/1» (.integer n) = .ok (.float value)) :
    Elixir.BeamJQ.Comparison.«compare/4» (special name) (.integer n) depth (.atom "unbounded") =
      Elixir.BeamJQ.Number.«order/2» (.atom name) (.float value) :=
  (numeric_key_compare _ _ _ (rank_special name) (rank_integer n)).trans
    (compare_special_int name n value converted)

private theorem numeric_int_wrap (n : Int) (name : String) (depth : Term)
    {value : Term.FiniteFloat}
    (converted : Elixir.BeamJQ.Number.«double/1» (.integer n) = .ok (.float value)) :
    Elixir.BeamJQ.Comparison.«compare/4» (.integer n) (special name) depth (.atom "unbounded") =
      Elixir.BeamJQ.Number.«order/2» (.float value) (.atom name) :=
  (numeric_key_compare _ _ _ (rank_integer n) (rank_special name)).trans
    (compare_int_special n name value converted)

private theorem numeric_wraps (x y : String) (depth : Term) :
    Elixir.BeamJQ.Comparison.«compare/4» (special x) (special y) depth (.atom "unbounded") =
      Elixir.BeamJQ.Number.«order/2» (.atom x) (.atom y) :=
  (numeric_key_compare _ _ _ (rank_special x) (rank_special y)).trans (compare_special_pair x y)

private theorem before_lt {x y : Term} (xs ys : List Term)
    (ordered : Elixir.BeamJQ.Comparison.«compare/4» x y (.integer 1) (.atom "unbounded") =
      .ok (.atom "lt")) :
    Elixir.BeamJQ.PathOrder.«before?/2» (Term.list (x :: xs)) (Term.list (y :: ys)) =
      .ok Term.true := by
  rw [before_distinct_heads _ _ _ _ _ ordered (by intro same; injection same with impossible; contradiction)]
  rfl

private theorem before_gt {x y : Term} (xs ys : List Term)
    (ordered : Elixir.BeamJQ.Comparison.«compare/4» x y (.integer 1) (.atom "unbounded") =
      .ok (.atom "gt")) :
    Elixir.BeamJQ.PathOrder.«before?/2» (Term.list (x :: xs)) (Term.list (y :: ys)) =
      .ok Term.false := by
  rw [before_distinct_heads _ _ _ _ _ ordered (by intro same; injection same with impossible; contradiction)]
  rfl

private theorem quoted_keys_differ {x y : Term}
    (oneIsWrapped : «is_integer/1» x = .ok Term.false ∨ «is_integer/1» y = .ok Term.false)
    (compared : Elixir.BeamJQ.Comparison.«compare/2» x y = .ok (.atom "lt") ∨
      Elixir.BeamJQ.Comparison.«compare/2» x y = .ok (.atom "gt")) :
    «same_deletion_group?/2» x y = .ok Term.false := by
  have skipIntegerCase : Lynx.Except.andAlso («is_integer/1» x) («is_integer/1» y) = .ok Term.false := by
    rcases oneIsWrapped with left | right
    · rw [left]
      rfl
    · cases x <;> (first | exact right | rfl)
  unfold «same_deletion_group?/2»
  change Lynx.Except.guard (Lynx.Except.andAlso («is_integer/1» x) («is_integer/1» y))
    (fun _ => «=:=/2» x y) _ = _
  rw [skipIntegerCase]
  change (Elixir.BeamJQ.Comparison.«compare/2» x y >>= _) = _
  rcases compared with order | order <;> rw [order] <;> rfl

private theorem alias_batch_sort (dispatch : Dispatcher) (depth : Nat)
    (known : dispatch = Dispatcher.ofTable Erlang.program.fun_table depth) :
    Elixir.BeamJQ.PathOrder.«sort/1» dispatch
      (paths [[.integer 1, .integer 1], [nan], [.integer 0], [posInf], [.integer (-1), .integer 0], [negInf]]) =
      .ok (paths [[nan], [negInf], [.integer (-1), .integer 0], [.integer 0], [.integer 1, .integer 1], [posInf]]) := by
  subst dispatch
  let zero := Term.integer 0
  let one := Term.integer 1
  let minusOne := Term.integer (-1)
  let batch := paths [[one, one], [nan], [zero], [posInf], [minusOne, zero], [negInf]]
  have fallback : Elixir.BeamJQ.PathOrder.«ordered_values?/1» batch = .ok Term.false := by
    open Elixir.BeamJQ.PathOrder in
    simp [batch, paths, one, nan, Term.list, «ordered_values?/1», «ordered_value?/1»,
      «is_list/1», «is_number/1», Term.true, wrapped_key "nan"]
  change Elixir.BeamJQ.PathOrder.«sort/1» _ batch = _
  unfold Elixir.BeamJQ.PathOrder.«sort/1»
  rw [fallback]
  change Erlang.lists.«sort/2» (Dispatcher.ofTable Erlang.program.fun_table depth)
    (.function false "Elixir.BeamJQ.PathOrder" "before?" 2 #[]) batch = _
  have oneAfterNan := before_gt (x := one) (y := nan) [one] [] (by
    exact (numeric_int_wrap 1 "nan" _ double_one).trans (by rfl))
  have nanBeforeZero := before_lt (x := nan) (y := zero) [] [] (by
    exact (numeric_wrap_int "nan" 0 _ double_zero).trans (by rfl))
  have oneAfterZero := before_gt (x := one) (y := zero) [one] [] (numeric_ints 1 0 _)
  have nanBeforePositiveInfinity := before_lt (x := nan) (y := posInf) [] [] (by
    exact (numeric_wraps "nan" "positive_infinity" _).trans (by rfl))
  have zeroBeforePositiveInfinity := before_lt (x := zero) (y := posInf) [] [] (by
    exact (numeric_int_wrap 0 "positive_infinity" _ double_zero).trans (by rfl))
  have nanBeforeMinusOne := before_lt (x := nan) (y := minusOne) [] [zero] (by
    exact (numeric_wrap_int "nan" (-1) _ double_neg_one).trans (by rfl))
  have zeroAfterMinusOne := before_gt (x := zero) (y := minusOne) [] [zero] (numeric_ints 0 (-1) _)
  have nanBeforeNegativeInfinity := before_lt (x := nan) (y := negInf) [] [] (by
    exact (numeric_wraps "nan" "negative_infinity" _).trans (by rfl))
  have minusOneAfterNegativeInfinity := before_gt (x := minusOne) (y := negInf) [zero] [] (by
    exact (numeric_int_wrap (-1) "negative_infinity" _ double_neg_one).trans (by rfl))
  have positiveInfinityAfterNegativeInfinity := before_gt (x := posInf) (y := negInf) [] [] (by
    exact (numeric_wraps "positive_infinity" "negative_infinity" _).trans (by rfl))
  have minusOneBeforePositiveInfinity := before_lt (x := minusOne) (y := posInf) [zero] [] (by
    exact (numeric_int_wrap (-1) "positive_infinity" _ double_neg_one).trans (by rfl))
  have oneBeforePositiveInfinity := before_lt (x := one) (y := posInf) [one] [] (by
    exact (numeric_int_wrap 1 "positive_infinity" _ double_one).trans (by rfl))
  have negativeInfinityBeforeMinusOne := before_lt (x := negInf) (y := minusOne) [] [zero] (by
    exact (numeric_wrap_int "negative_infinity" (-1) _ double_neg_one).trans (by rfl))
  have positiveInfinityAfterMinusOne := before_gt (x := posInf) (y := minusOne) [] [zero] (by
    exact (numeric_wrap_int "positive_infinity" (-1) _ double_neg_one).trans (by rfl))
  have negativeInfinityBeforePositiveInfinity := before_lt (x := negInf) (y := posInf) [] [] (by
    exact (numeric_wraps "negative_infinity" "positive_infinity" _).trans (by rfl))
  open Erlang.lists in
  simp only [batch, paths, List.map_cons, List.map_nil, Term.list, «sort/2», «fsplit_2/6», «fsplit_2_1/7»,
    «fmergel/4», «rfmergel/4», «fmerge2_1/5», «fmerge2_2/5», «reverse/2»,
    Erlang.program.«Elixir.BeamJQ.PathOrder:before?/2».pure, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok,
    oneAfterNan, nanBeforeZero, oneAfterZero,
    nanBeforePositiveInfinity, zeroBeforePositiveInfinity, nanBeforeMinusOne,
    zeroAfterMinusOne, nanBeforeNegativeInfinity, minusOneAfterNegativeInfinity,
    positiveInfinityAfterNegativeInfinity, minusOneBeforePositiveInfinity, oneBeforePositiveInfinity,
    negativeInfinityBeforeMinusOne, positiveInfinityAfterMinusOne, negativeInfinityBeforePositiveInfinity, Term.true, Term.false]
  rfl

private theorem double_index_trunc (value : Term.FiniteFloat) (n : Int)
    (exactValue : value.toRat = n) :
    «trunc/1» (.float value) = .ok (.integer n) := by
  simp [«trunc/1», exactValue]

private theorem trunc_zero : «trunc/1» (.float ⟨false, 0, 0⟩) = .ok (.integer 0) :=
  double_index_trunc _ 0 (by decide +kernel)
private theorem trunc_one : «trunc/1» (.float ⟨false, 1023, 0⟩) = .ok (.integer 1) :=
  double_index_trunc _ 1 (by decide +kernel)
private theorem trunc_two : «trunc/1» (.float ⟨false, 1024, 0⟩) = .ok (.integer 2) :=
  double_index_trunc _ 2 (by decide +kernel)
private theorem trunc_neg_one : «trunc/1» (.float ⟨true, 1023, 0⟩) = .ok (.integer (-1)) :=
  double_index_trunc _ (-1) (by decide +kernel)

private theorem index_one : «index/1» (.integer 1) = .ok (.integer 1) := by
  unfold «index/1»
  rw [double_one, Lynx.Except.ok_bind]
  change («trunc/1» (.float ⟨false, 1023, 0⟩) >>= _) = _
  rw [trunc_one]
  rfl

private theorem index_neg_one : «index/1» (.integer (-1)) = .ok (.integer (-1)) := by
  unfold «index/1»
  rw [double_neg_one, Lynx.Except.ok_bind]
  change («trunc/1» (.float ⟨true, 1023, 0⟩) >>= _) = _
  rw [trunc_neg_one]
  rfl

private def span (first last : Int) : Term := .tuple #[.integer first, .integer last]

private theorem span_nonnegative (n : Int) (value : Term.FiniteFloat) (items size : Term)
    (converted : Elixir.BeamJQ.Number.«double/1» (.integer n) = .ok (.float value))
    (nonnegative : «</2» (.float value) (.integer 0) = .ok Term.false)
    (truncated : «trunc/1» (.float value) = .ok (.integer n)) :
    «deletion_span/3» (.integer n) items size = .ok (ok (span n (n + 1))) := by
  unfold «deletion_span/3»
  simp [«is_number/1», converted, nonnegative, truncated, Elixir.BeamJQ.ArrayDeletion.«index_span/2»,
    «+/2_integers», Term.true, Term.false, span, ok]

private theorem span_zero (items size : Term) :
    «deletion_span/3» (.integer 0) items size = .ok (ok (span 0 1)) :=
  span_nonnegative 0 _ items size double_zero (by rw [«</2», Term.compare_step]; rfl) trunc_zero

private theorem span_one (items size : Term) :
    «deletion_span/3» (.integer 1) items size = .ok (ok (span 1 2)) := by
  apply span_nonnegative _ _ _ _ double_one _ trunc_one
  have greater : Term.compare (Term.fuel (.float ⟨false, 1023, 0⟩) (.integer 0))
      (.float ⟨false, 1023, 0⟩) (.integer 0) = .gt := by rw [Term.compare_step]; decide +kernel
  simp [«</2», greater]

private theorem span_two (items size : Term) :
    «deletion_span/3» (.integer 2) items size = .ok (ok (span 2 3)) := by
  apply span_nonnegative _ _ _ _ double_two _ trunc_two
  have greater : Term.compare (Term.fuel (.float ⟨false, 1024, 0⟩) (.integer 0))
      (.float ⟨false, 1024, 0⟩) (.integer 0) = .gt := by rw [Term.compare_step]; decide +kernel
  simp [«</2», greater]

private theorem skip_special (name : String) (items size : Term) :
    «deletion_span/3» (special name) items size = .ok (.atom "skip") := by
  have nonnegative : «</2» (.atom name) (.integer 0) = .ok Term.false := by
    rw [«</2», Term.compare_step]
    rfl
  unfold «deletion_span/3»
  have unwrapped := double_special name
  unfold special at unwrapped
  simp [special, «is_number/1», «is_tuple/1», «tuple_size/1», «==/2», «element/2», Term.true,
    Term.false, unwrapped, nonnegative]

local macro "execute_array_deletion" : tactic =>
  `(tactic| (
    simp [arr, array, Term.list, «delete_keys/2», «is_list/1», «deletion_spans/2»,
      «length/1», «deletion_spans/4», skip_special, span_zero, span_one, span_two, ok, span,
      Elixir.BeamJQ.ArrayDeletion.«discard/2», Elixir.BeamJQ.ArrayDeletion.«collect/2»,
      Elixir.BeamJQ.ArrayDeletion.«mark/3», «</2_integers», «+/2_integers»,
      Elixir.BeamJQ.ArrayDeletion.«discard/3», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3»]
    all_goals rfl))

private theorem access_alias_last (unrelated old : Term) (index : Int)
    (isAlias : index = 1 ∨ index = -1) :
    «access/2» (arr [unrelated, old]) (.integer index) = .ok (ok old) := by
  rcases isAlias with rfl | rfl <;>
    (conv => lhs; unfold «access/2» arr array) <;>
    simp [«access/2», index_one, index_neg_one, «is_number/1», «is_list/1», «array_at/2»,
      «normalize_index/2», Elixir.BeamJQ.ArrayDeletion.«position/2», «array_at_position/2»,
      «length/1», «</2_integers», «+/2_integers», Term.true, Term.false, ok]

private theorem put_alias_last (unrelated old new : Term) (index : Int)
    (isAlias : index = 1 ∨ index = -1) :
    «put/3» (arr [unrelated, old]) (.integer index) new = .ok (ok (arr [unrelated, new])) := by
  have upper : compare (1 : Int) 536870911 = .lt := by decide +kernel
  rcases isAlias with rfl | rfl <;>
    (conv => lhs; unfold «put/3» arr array) <;>
    simp [«put/3», «put_index/3», «write_index/2», index_one, index_neg_one, «is_number/1»,
      «is_list/1», «is_map/1», «==/2», «=:=/2», «is_integer/1», «normalize_index/2»,
      Elixir.BeamJQ.ArrayDeletion.«position/2», «length/1», «</2_integers», «>/2», «+/2_integers»,
      arr, array, ok, Term.true, Term.false, Elixir.List.«replace_at/3», upper]
  all_goals
    change (Elixir.List.«do_replace_at/3» (Term.list [unrelated, old]) (.integer 1) new >>= _) = _
    rw [Elixir.List.«do_replace_at/3»]
    simp [«-/2_integers», Elixir.List.«do_replace_at/3»]
    intro impossible
    injection impossible
    omega

private theorem singleton_sort (dispatch : Dispatcher) (path : List Term)
    (selectsFallback : Elixir.BeamJQ.PathOrder.«ordered_values?/1» (paths [path]) = .ok Term.false) :
    Elixir.BeamJQ.PathOrder.«sort/1» dispatch (paths [path]) = .ok (paths [path]) := by
  unfold Elixir.BeamJQ.PathOrder.«sort/1»
  rw [selectsFallback]
  rfl

theorem deletes_full_ieee_slice (depth : Nat) (first second third fourth : Term) :
    Lynx.apply «deletes_full_ieee_slice:ensures/4» Erlang.program.fun_table depth first second third fourth =
      .ok Term.true := by
  let dispatch := Dispatcher.ofTable Erlang.program.fun_table depth
  let key := sliceKey negInf nan
  let root := arr [first, second, third, fourth]
  let batch := paths [[key]]
  let output := deleted (arr [])
  have prepared : Elixir.BeamJQ.ObjectDeletion.«prepare/2» batch (.integer 10000) = .ok (.atom "fallback") := by
    open Elixir.BeamJQ.ObjectDeletion in
    simp only [batch, paths, key, Term.list, List.map_cons, List.map_nil, «prepare/2», «prepare/3»,
      «normalize_path/2», «normalize_keys/1», «selector/1», «integer_selector/1»]
    rfl
  have ordered : Elixir.BeamJQ.PathOrder.«sort/1» dispatch batch = .ok batch := by
    apply singleton_sort
    open Elixir.BeamJQ.PathOrder in
    simp [paths, Term.list, «ordered_values?/1», «ordered_value?/1», «is_list/1», Term.true,
      key, negInf, nan, wrapped_slice "negative_infinity" "nan"]
  have removed : «delete_sorted/2» root batch = .ok output := by
    apply run_validated root output [[key]]
    · simp [paths, Term.list, «validate_paths/2», «validate_depth/1», «items/1», «length/1»,
        «is_list/1», «=</2_integers», Erlang.lists.«reverse/2», Term.true, ok]
    · apply removes_terminal
      have span : «deletion_span/3» key (Term.list [first, second, third, fourth]) (.integer 4) =
          .ok (ok (.tuple #[.integer 0, .integer 4])) := by
        unfold «deletion_span/3»
        change («slice_range/2» (.integer 4) (sliceKey negInf nan) >>= _) = _
        rw [full_bound_slice]
        rfl
      open Elixir.BeamJQ.ArrayDeletion in
      simp [arr, array, Term.list, «delete_keys/2», «is_list/1», «deletion_spans/2»,
        «length/1», «deletion_spans/4», span, ok, «discard/2», «collect/2», «mark/3»,
        «</2_integers», «+/2_integers», «discard/3», Erlang.maps.«put/3», Elixir.Map.«get/2», Elixir.Map.«get/3»]
      rfl
  change («slice_key/2» negInf nan >>= fun key =>
      «delete/2» dispatch root (array (paths [[key]])) >>= fun actual => «=:=/2» actual output) = _
  rw [make_slice_key, Lynx.Except.ok_bind, delete_via_fallback dispatch root batch batch output prepared ordered removed,
    Lynx.Except.ok_bind]
  simp [«=:=/2»]

theorem deletes_ieee_aliases (depth : Nat) (unrelated first second third fourth : Term) :
    Lynx.apply «deletes_ieee_aliases:ensures/5» Erlang.program.fun_table depth unrelated first second third fourth =
      .ok Term.true := by
  let dispatch := Dispatcher.ofTable Erlang.program.fun_table depth
  let zero := Term.integer 0
  let one := Term.integer 1
  let minusOne := Term.integer (-1)
  let before := arr [first, second, third, fourth]
  let intermediate := arr [second, third, fourth]
  let final := arr [second, fourth]
  let root := arr [unrelated, before]
  let output := deleted (arr [final])
  let input := paths [[one, one], [nan], [zero], [posInf], [minusOne, zero], [negInf]]
  let sorted := [[nan], [negInf], [minusOne, zero], [zero], [one, one], [posInf]]
  have prepared : Elixir.BeamJQ.ObjectDeletion.«prepare/2» input (.integer 10000) = .ok (.atom "fallback") := by
    open Elixir.BeamJQ.ObjectDeletion in
    simp [input, paths, one, Term.list, «prepare/2», «prepare/3», «normalize_path/2»,
      «normalize_keys/1», «selector/1», «integer_selector/1», «is_list/1», «length/1»,
      «=</2_integers», «>=/2_integers», «is_integer/1», Term.true, Term.false, nan, special]
    change (Elixir.BeamJQ.ObjectDeletion.«insert/2» (.map []) (Term.list [one, one]) >>= fun _ =>
      Except.ok (Term.atom "fallback")) = _
    simp [Term.list, Elixir.BeamJQ.ObjectDeletion.«insert/2», Elixir.Map.«get/3»,
      Term.getMapKeys, Erlang.maps.«put/3»]
  have order : Elixir.BeamJQ.PathOrder.«sort/1» dispatch input = .ok (paths sorted) :=
    alias_batch_sort dispatch depth rfl
  have g1 : «same_deletion_group?/2» nan negInf = .ok Term.false :=
    quoted_keys_differ (.inl rfl) (.inl (by
      exact (numeric_wraps "nan" "negative_infinity" (.integer 0)).trans (by rfl)))
  have g2 : «same_deletion_group?/2» negInf minusOne = .ok Term.false :=
    quoted_keys_differ (.inl rfl) (.inl (by
      exact (numeric_wrap_int "negative_infinity" (-1) (.integer 0) double_neg_one).trans (by rfl)))
  have g3 : «same_deletion_group?/2» minusOne zero = .ok Term.false := by
    unfold «same_deletion_group?/2»
    rfl
  have g4 : «same_deletion_group?/2» zero one = .ok Term.false := by
    unfold «same_deletion_group?/2»
    rfl
  have g5 : «same_deletion_group?/2» one posInf = .ok Term.false :=
    quoted_keys_differ (.inr rfl) (.inl (by
      exact (numeric_int_wrap 1 "positive_infinity" (.integer 0) double_one).trans (by rfl)))
  have readFirst : «access/2» root minusOne = .ok (ok before) :=
    access_alias_last unrelated before (-1) (.inr rfl)
  have writeFirst : «put/3» root minusOne intermediate = .ok (ok (arr [unrelated, intermediate])) :=
    put_alias_last unrelated before intermediate (-1) (.inr rfl)
  have readSecond : «access/2» (arr [unrelated, intermediate]) one = .ok (ok intermediate) :=
    access_alias_last unrelated intermediate 1 (.inl rfl)
  have writeSecond : «put/3» (arr [unrelated, intermediate]) one final = .ok (ok (arr [unrelated, final])) :=
    put_alias_last unrelated intermediate final 1 (.inl rfl)
  have dropFirst : «delete_keys/2» before (Term.list [zero]) = .ok (ok intermediate) := by
    dsimp [before, intermediate, zero]
    execute_array_deletion
  have dropSecond : «delete_keys/2» intermediate (Term.list [one]) = .ok (ok final) := by
    dsimp [intermediate, final, one]
    execute_array_deletion
  have dropOuter : «delete_keys/2» (arr [unrelated, final]) (Term.list [nan, negInf, zero, posInf]) =
      .ok (ok (arr [final])) := by
    dsimp [nan, negInf, zero, posInf]
    execute_array_deletion
  have childFirst := edits_array_child root minusOne zero
    (Term.list [first, second, third, fourth]) intermediate (arr [unrelated, intermediate])
    readFirst dropFirst writeFirst
  have childSecond := edits_array_child (arr [unrelated, intermediate]) one one
    (Term.list [second, third, fourth]) final (arr [unrelated, final])
    readSecond dropSecond writeSecond
  simp only [root, paths, List.map_cons, List.map_nil, Term.list] at childFirst
  simp only [paths, List.map_cons, List.map_nil, Term.list] at childSecond
  simp only [Term.list] at dropOuter
  have removed : «delete_sorted/2» root (paths sorted) = .ok output := by
    apply run_validated
    · simp [sorted, paths, Term.list, «validate_paths/2», «validate_depth/1», «items/1», «length/1»,
        «is_list/1», «=</2_integers», Erlang.lists.«reverse/2», Term.true, ok]
    · simp [sorted, root, paths, List.map_cons, List.map_nil, Term.list, «traverse_deletion/2»,
        «delete_groups/4», «take_deletion_group/3», Erlang.lists.«reverse/2», Term.false, g1, g2, g3, g4, g5,
        childFirst, childSecond, dropOuter, ok, deleted, Term.true, Term.isMember]
      rfl
  change («delete/2» dispatch root (array input) >>= fun actual => «=:=/2» actual output) = _
  rw [delete_via_fallback dispatch root input _ output prepared order removed, Lynx.Except.ok_bind]
  simp [«=:=/2»]

private theorem int_before_slice (depth : Term) :
    Elixir.BeamJQ.Comparison.«compare/4» (.integer 2) (sliceKey nan posInf) depth (.atom "unbounded") =
      .ok (.atom "lt") := by
  open Elixir.BeamJQ.Comparison in
  have rankMap : «rank/1» (sliceKey nan posInf) = .ok (.integer 6) := by rfl
  unfold Elixir.BeamJQ.Comparison.«compare/4»
  simp [rank_integer, rankMap, «==/2», Term.false]
  rfl

private theorem slice_after_int (depth : Term) :
    Elixir.BeamJQ.Comparison.«compare/4» (sliceKey nan posInf) (.integer 2) depth (.atom "unbounded") =
      .ok (.atom "gt") := by
  open Elixir.BeamJQ.Comparison in
  have rankMap : «rank/1» (sliceKey nan posInf) = .ok (.integer 6) := by rfl
  unfold Elixir.BeamJQ.Comparison.«compare/4»
  simp [rank_integer, rankMap, «==/2», Term.false]
  rfl

private theorem slice_is_read (first second third fourth : Term) :
    «access/2» (arr [first, second, third, fourth]) (sliceKey nan posInf) =
      .ok (ok (arr [first, second, third, fourth])) := by
  conv => lhs; unfold «access/2» arr array
  unfold «access/2»
  simp [nested_bound_slice, «length/1», Elixir.BeamJQ.ArrayDeletion.«slice/3», arr, array, ok]
  rfl

private theorem slice_is_written (first second third fourth : Term) :
    «put/3» (arr [first, second, third, fourth]) (sliceKey nan posInf) (arr [first, third, fourth]) =
      .ok (ok (arr [first, third, fourth])) := by
  conv => lhs; unfold «put/3» arr array
  unfold «put/3»
  simp [nested_bound_slice, «length/1», Elixir.BeamJQ.ArrayDeletion.«splice/4», arr, array, ok]
  rfl

theorem deletes_inside_ieee_slice (depth : Nat) (first second third fourth : Term) :
    Lynx.apply «deletes_inside_ieee_slice:ensures/4» Erlang.program.fun_table depth first second third fourth =
      .ok Term.true := by
  let dispatch := Dispatcher.ofTable Erlang.program.fun_table depth
  let key := sliceKey nan posInf
  let root := arr [first, second, third, fourth]
  let edited := arr [first, third, fourth]
  let output := deleted (arr [first, third])
  let one := Term.integer 1
  let two := Term.integer 2
  let input := paths [[key, one], [two], [nan]]
  let sorted := [[nan], [two], [key, one]]
  have prepared : Elixir.BeamJQ.ObjectDeletion.«prepare/2» input (.integer 10000) = .ok (.atom "fallback") := by
    open Elixir.BeamJQ.ObjectDeletion in
    simp only [input, paths, key, Term.list, List.map_cons, List.map_nil, «prepare/2», «prepare/3»,
      «normalize_path/2», «normalize_keys/1», «selector/1», «integer_selector/1»]
    rfl
  have ordered : Elixir.BeamJQ.PathOrder.«sort/1» dispatch input = .ok (paths sorted) := by
    open Elixir.BeamJQ.PathOrder in
    have fallback : «ordered_values?/1» input = .ok Term.false := by
      simp [input, paths, Term.list, «ordered_values?/1», «ordered_value?/1», «is_list/1», Term.true,
        key, nan, posInf, wrapped_slice "nan" "positive_infinity"]
    open Elixir.BeamJQ.PathOrder in
    unfold «sort/1»
    rw [fallback]
    change Erlang.lists.«sort/2» (Dispatcher.ofTable Erlang.program.fun_table depth)
      (.function false "Elixir.BeamJQ.PathOrder" "before?" 2 #[]) input = _
    have b1 := before_gt (x := key) (y := two) [one] [] (slice_after_int (.integer 1))
    have b2 := before_gt (x := two) (y := nan) [] [] (by
      exact (numeric_int_wrap 2 "nan" _ double_two).trans (by rfl))
    open Erlang.lists in
    simp only [input, sorted, paths, Term.list, List.map_cons, List.map_nil, «sort/2», «fsplit_2/6»,
      «fmergel/4», Erlang.program.«Elixir.BeamJQ.PathOrder:before?/2».pure,
      b1, b2, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok, Term.false]
  have g1 : «same_deletion_group?/2» nan two = .ok Term.false :=
    quoted_keys_differ (.inl rfl) (.inl (by
      exact (numeric_wrap_int "nan" 2 (.integer 0) double_two).trans (by rfl)))
  have g2 : «same_deletion_group?/2» two key = .ok Term.false :=
    quoted_keys_differ (.inr rfl) (.inl (int_before_slice (.integer 0)))
  have dropInner : «delete_keys/2» root (Term.list [one]) = .ok (ok edited) := by
    dsimp [root, edited, one]
    execute_array_deletion
  have dropOuter : «delete_keys/2» edited (Term.list [nan, two]) = .ok (ok (arr [first, third])) := by
    dsimp [edited, nan, two]
    execute_array_deletion
  have read : «access/2» root key = .ok (ok root) := slice_is_read first second third fourth
  have write : «put/3» root key edited = .ok (ok edited) := slice_is_written first second third fourth
  have child := edits_array_child root key one
    (Term.list [first, second, third, fourth]) edited edited read dropInner write
  simp only [paths, List.map_cons, List.map_nil, Term.list] at child
  simp only [Term.list] at dropOuter
  have removed : «delete_sorted/2» root (paths sorted) = .ok output := by
    apply run_validated
    · simp [sorted, paths, Term.list, «validate_paths/2», «validate_depth/1», «items/1», «length/1»,
        «is_list/1», «=</2_integers», Erlang.lists.«reverse/2», Term.true, ok]
    · simp [sorted, paths, List.map_cons, List.map_nil, Term.list, «traverse_deletion/2»,
        «delete_groups/4», «take_deletion_group/3», Erlang.lists.«reverse/2»,
        Term.false, g1, g2, child, dropOuter, ok, deleted, Term.true, Term.isMember]
      rfl
  change («slice_key/2» nan posInf >>= fun key =>
      «delete/2» dispatch root (array (paths [[key, one], [two], [nan]])) >>= fun actual => «=:=/2» actual output) = _
  rw [make_slice_key, Lynx.Except.ok_bind, delete_via_fallback dispatch root input _ output prepared ordered removed,
    Lynx.Except.ok_bind]
  simp [«=:=/2»]

end Elixir.BeamJQ.IEEEPathOrderLawsTest
