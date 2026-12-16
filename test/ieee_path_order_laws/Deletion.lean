module

public import Order
public import SignedFallback
public import FourPathSort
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

private theorem delete_after_prepare_fallback (dispatch : Dispatcher) (root batch output : Term)
    (prepared : Elixir.BeamJQ.ObjectDeletion.«prepare/2» batch (.integer 10000) = .ok (.atom "fallback"))
    (removed : «delete_mixed/2» dispatch root batch = .ok output) :
    «delete/2» dispatch root (array batch) = .ok output := by
  unfold «delete/2» array
  change (Elixir.BeamJQ.ObjectDeletion.«prepare/2» batch (.integer 10000) >>= _) = _
  rw [prepared, Lynx.Except.ok_bind]
  exact removed

private theorem delete_via_fallback (dispatch : Dispatcher) (root batch sorted output : Term)
    (prepared : Elixir.BeamJQ.ObjectDeletion.«prepare/2» batch (.integer 10000) = .ok (.atom "fallback"))
    (ordered : Elixir.BeamJQ.PathOrder.«sort/1» dispatch batch = .ok sorted)
    (removed : «delete_sorted/2» root sorted = .ok output) :
    «delete/2» dispatch root (array batch) = .ok output := by
  apply delete_after_prepare_fallback _ _ _ _ prepared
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

private theorem writes_edited_child (root selector children original edited output : Term)
    (read : «access/2» root selector = .ok (ok (array original)))
    (walked : «traverse_deletion/2» (array original) children = .ok (deleted edited))
    (write : «put/3» root selector edited = .ok (ok output)) :
    «delete_child/3» root selector children = .ok (deleted output) := by
  unfold «delete_child/3»
  rw [read, Lynx.Except.ok_bind]
  change («traverse_deletion/2» (array original) children >>= _) = _
  rw [walked, Lynx.Except.ok_bind]
  change («put/3» root selector edited >>= _) = _
  rw [write]
  rfl

private theorem edits_array_child (root selector index original edited output : Term)
    (read : «access/2» root selector = .ok (ok (array original)))
    (removed : «delete_keys/2» (array original) (Term.list [index]) = .ok (ok edited))
    (write : «put/3» root selector edited = .ok (ok output)) :
    «delete_child/3» root selector (paths [[index]]) = .ok (deleted output) :=
  writes_edited_child root selector (paths [[index]]) original edited output read
    (removes_terminal original index edited removed) write

private theorem full_slice_range (first last : Term) (size : Nat)
    (lower : «slice_bound/3» first (.integer size) (.integer 0) = .ok (ok (.integer 0)))
    (upper : «slice_bound/3» last (.integer size) (.integer size) = .ok (ok (.integer size))) :
    «slice_range/2» (.integer size) (sliceKey first last) =
      .ok (.tuple #[.atom "ok", .integer 0, .integer size]) := by
  unfold «slice_range/2»
  have fields : ∃ data,
      Elixir.BeamJQ.Object.«fields/1» (sliceKey first last) = .ok data ∧
      Term.getMapKeys
        [.bitstring ⟨#[101, 110, 100]⟩ 0 (by decide),
         .bitstring ⟨#[115, 116, 97, 114, 116]⟩ 0 (by decide)] data = [last, first] := ⟨_, rfl, rfl⟩
  obtain ⟨data, read, keys⟩ := fields
  rw [read, Lynx.Except.ok_bind]
  simp only [keys, lower, upper, Lynx.Except.ok_bind, ok]
  simp [Elixir.BeamJQ.ArrayDeletion.«slice_span/2», «floor/1», «ceil/1», «max/2»,
    Int.isGE_compare]
  intro empty
  simp [empty]

private theorem full_bound_slice (size : Nat) :
    «slice_range/2» (.integer size) (sliceKey negInf nan) =
      .ok (.tuple #[.atom "ok", .integer 0, .integer size]) := by
  apply full_slice_range
  · unfold «slice_bound/3» negInf special
    simp only [Elixir.BeamJQ.Number.«double/1»]
    rfl
  · unfold «slice_bound/3» nan special
    simp only [Elixir.BeamJQ.Number.«double/1»]
    rfl

private theorem nested_bound_slice (size : Nat) :
    «slice_range/2» (.integer size) (sliceKey nan posInf) =
      .ok (.tuple #[.atom "ok", .integer 0, .integer size]) := by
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
  let entries := [(startKey, special first), (endKey, special last)]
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

private theorem ordered_integer_heads {a b : Int} (left right : List Term) (before : a < b) :
    Elixir.BeamJQ.PathOrder.«before?/2» (Term.list (.integer a :: left)) (Term.list (.integer b :: right)) =
      .ok Term.true := by
  apply before_lt
  have unequal : a ≠ b := by omega
  simpa [unequal, before] using numeric_ints a b (.integer 1)

private theorem reversed_integer_heads {a b : Int} (left right : List Term) (after : b < a) :
    Elixir.BeamJQ.PathOrder.«before?/2» (Term.list (.integer a :: left)) (Term.list (.integer b :: right)) =
      .ok Term.false := by
  apply before_gt
  have unequal : a ≠ b := by omega
  have notBefore : ¬ a < b := by omega
  simpa [unequal, notBefore] using numeric_ints a b (.integer 1)

private theorem sorts_four_signed_paths (depth : Nat) (input : List (List Term))
    (a b c d : Int) (as bs cs ds : List Term)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (permuted : input.Perm [.integer a :: as, .integer b :: bs, .integer c :: cs, .integer d :: ds])
    (fallback : Elixir.BeamJQ.PathOrder.«ordered_values?/1» (paths input) = .ok Term.false) :
    Elixir.BeamJQ.PathOrder.«sort/1» (Dispatcher.ofTable Erlang.program.fun_table depth) (paths input) =
      .ok (paths [.integer a :: as, .integer b :: bs, .integer c :: cs, .integer d :: ds]) := by
  unfold Elixir.BeamJQ.PathOrder.«sort/1»
  rw [fallback]
  change Erlang.lists.«sort/2» (Dispatcher.ofTable Erlang.program.fun_table depth)
    (.function false "Elixir.BeamJQ.PathOrder" "before?" 2 #[]) (paths input) = _
  apply sorts_four_distinct_paths (permuted := permuted.map Term.list)
  all_goals rw [Erlang.program.«Elixir.BeamJQ.PathOrder:before?/2».pure]
  all_goals first | exact ordered_integer_heads _ _ (by omega) | exact reversed_integer_heads _ _ (by omega)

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
private theorem index_one : «index/1» (.integer 1) = .ok (.integer 1) :=
  bounded_integer_index 1 (by decide) (by decide)

private theorem index_neg_one : «index/1» (.integer (-1)) = .ok (.integer (-1)) :=
  bounded_integer_index (-1) (by decide) (by decide)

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

private theorem reference_without (items : List Term) (index : Nat) :
    «without_at/2» (Term.list items) (.integer index) = .ok (Term.list (items.eraseIdx index)) := by
  induction items generalizing index with
  | nil => unfold «without_at/2»; rfl
  | cons item tail ih =>
    cases index with
    | zero => unfold «without_at/2»; rfl
    | succ index =>
      have notZero : (index : Int) + 1 ≠ 0 := by omega
      conv => lhs; unfold «without_at/2»
      simp [«-/2_integers», notZero, ih]

private theorem without_zero (items : List Term) :
    «without_at/2» (Term.list items) (.integer 0) = .ok (Term.list (items.eraseIdx 0)) :=
  reference_without items 0

private theorem without_one (items : List Term) :
    «without_at/2» (Term.list items) (.integer 1) = .ok (Term.list (items.eraseIdx 1)) :=
  reference_without items 1

private theorem without_two (items : List Term) :
    «without_at/2» (Term.list items) (.integer 2) = .ok (Term.list (items.eraseIdx 2)) :=
  reference_without items 2

private theorem deletes_from_array (items result : List Term) (keys : List Term) (spans : Term)
    (spansBuilt : «deletion_spans/4» (Term.list keys) (Term.list items) (.integer items.length) .nil =
      .ok (ok spans))
    (discarded : Elixir.BeamJQ.ArrayDeletion.«discard/2» (Term.list items) spans =
      .ok (Term.list result)) (nonempty : keys ≠ []) :
    «delete_keys/2» (arr items) (Term.list keys) = .ok (ok (arr result)) := by
  have computed : «deletion_spans/2» (Term.list keys) (Term.list items) = .ok (ok spans) := by
    unfold «deletion_spans/2»
    rw [array_length, Lynx.Except.ok_bind, spansBuilt]
  cases keys with
  | nil => contradiction
  | cons key rest =>
    simp only [Term.list] at computed
    cases items <;>
      simp [«delete_keys/2», arr, array, «is_list/1», computed, discarded, ok]

private theorem deletes_slot (items : List Term) (index : Nat)
    (selection : «deletion_span/3» (.integer index) (Term.list items) (.integer items.length) =
      .ok (ok (span index (index + 1)))) :
    «delete_keys/2» (arr items) (Term.list [.integer index]) = .ok (ok (arr (items.eraseIdx index))) := by
  apply deletes_from_array items _ [.integer index] (Term.list [span index (index + 1)])
  · simp [«deletion_spans/4», selection, ok]
  · exact discard_index items index
  · simp

private def positiveHalf : Term.FiniteFloat := ⟨false, 1022, 0⟩
private def wrappedHalf : Term := .tuple #[.atom "number", .float positiveHalf]

private theorem removes_wrapped_zero (items : List Term) :
    «traverse_deletion/2» (arr items) (paths [[wrappedHalf]]) =
      .ok (deleted (arr (items.eraseIdx 0))) := by
  apply removes_terminal
  have converted : Elixir.BeamJQ.Number.«double/1» wrappedHalf = .ok (.float positiveHalf) := by
    unfold Elixir.BeamJQ.Number.«double/1» wrappedHalf
    rfl
  have nonnegative : «</2» (.float positiveHalf) (.integer 0) = .ok Term.false := by
    have greater : Term.compare (Term.fuel (.float positiveHalf) (.integer 0))
        (.float positiveHalf) (.integer 0) = .gt := by rw [Term.compare_step]; decide +kernel
    simp [«</2», greater]
  have truncated : «trunc/1» (.float positiveHalf) = .ok (.integer 0) := by
    have value : positiveHalf.toRat = (1/2 : Rat) := by decide +kernel
    simp [«trunc/1», value]
    decide +kernel
  have picked : «deletion_span/3» wrappedHalf (Term.list items) (.integer items.length) =
      .ok (ok (span 0 1)) := by
    unfold wrappedHalf at converted
    unfold «deletion_span/3»
    simp [converted, nonnegative, truncated, wrappedHalf, «is_number/1», «is_tuple/1», «tuple_size/1»,
      «element/2», «==/2», Term.true, Term.false, Elixir.BeamJQ.ArrayDeletion.«index_span/2», span, ok]
  apply deletes_from_array items _ [wrappedHalf] (Term.list [span 0 1])
  · simp [«deletion_spans/4», picked, ok]
  · exact discard_index items 0
  · simp

theorem deletes_two_unsorted_signed_aliases (depth : Nat) (left sibling right leftLength rightLength : Term)
    (required : «deletes_two_unsorted_signed_aliases:requires/5» left sibling right leftLength rightLength =
      .ok Term.true) :
    Lynx.apply «deletes_two_unsorted_signed_aliases:ensures/5» Erlang.program.fun_table depth
      left sibling right leftLength rightLength = .ok Term.true := by
  unfold «deletes_two_unsorted_signed_aliases:requires/5» at required
  obtain ⟨_, measuredLeft, accepted⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  simp only [Term.true, Lynx.Except.andAlso_eq_true] at accepted
  obtain ⟨_, checkedRight⟩ := accepted
  obtain ⟨_, measuredRight, _⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp checkedRight
  obtain ⟨leftItems, rfl, rfl⟩ := decoded_array measuredLeft
  obtain ⟨rightItems, rfl, rfl⟩ := decoded_array measuredRight
  let dispatch := Dispatcher.ofTable Erlang.program.fun_table depth
  let zero := Term.integer 0
  let one := Term.integer 1
  let leftNegative := [Term.integer (-3), wrappedHalf]
  let rightNegative := [Term.integer (-1), zero]
  let leftPositive := [zero, one]
  let rightPositive := [Term.integer 2, one]
  let input := [leftNegative, rightPositive, rightNegative, leftPositive]
  let sorted := [leftNegative, rightNegative, leftPositive, rightPositive]
  let root := arr [arr leftItems, sibling, arr rightItems]
  let leftShift := leftItems.eraseIdx 0
  let rightShift := rightItems.eraseIdx 0
  let output := deleted (arr [arr (leftShift.eraseIdx 1), sibling, arr (rightShift.eraseIdx 1)])
  let singleton (key : Term) : SignedBatches.Descendants := ⟨⟨key, []⟩, []⟩
  let slots : List SignedBatches.Slot :=
    [.edit (arr leftItems) (arr leftShift) (arr (leftShift.eraseIdx 1))
       (singleton wrappedHalf) (singleton one) true true,
     .keep sibling,
     .edit (arr rightItems) (arr rightShift) (arr (rightShift.eraseIdx 1))
       (singleton zero) (singleton one) true true]
  have secondEdit (items : List Term) :
      SignedBatches.LocalEdit (arr items) (singleton one) (arr (items.eraseIdx 1)) true := by
    refine .write (changed := true) (by simp [arr, array]) ?_
    change «traverse_deletion/2» (arr items) (paths [[one]]) = .ok (deleted (arr (items.eraseIdx 1)))
    exact removes_terminal (Term.list items) one _ (deletes_slot items 1 (span_one _ _))
  have firstLeft : SignedBatches.LocalEdit (arr leftItems) (singleton wrappedHalf) (arr leftShift) true := by
    refine .write (changed := true) (by simp [arr, array]) ?_
    change «traverse_deletion/2» (arr leftItems) (paths [[wrappedHalf]]) = .ok (deleted (arr leftShift))
    exact removes_wrapped_zero leftItems
  have firstRight : SignedBatches.LocalEdit (arr rightItems) (singleton zero) (arr rightShift) true := by
    refine .write (changed := true) (by simp [arr, array]) ?_
    change «traverse_deletion/2» (arr rightItems) (paths [[zero]]) = .ok (deleted (arr rightShift))
    exact removes_terminal (Term.list rightItems) zero _ (deletes_slot rightItems 0 (span_zero _ _))
  have valid : SignedBatches.ValidSlots 0 slots :=
    .cons (.edit (by simp) (by simp) firstLeft (secondEdit leftShift))
      (.cons (.keep sibling) (.cons (.edit (by simp) (by simp) firstRight (secondEdit rightShift)) (.nil _)))
  have within : ∀ path ∈ SignedBatches.batchPaths (SignedBatches.signedGroups slots), path.length ≤ 10000 := by
    change ∀ path ∈ sorted, path.length ≤ 10000
    intro path member
    simp only [sorted, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> decide
  have onePath : ∀ group ∈ SignedBatches.signedGroups slots, group.paths.length = 1 := by
    intro group member
    simp [slots, SignedBatches.signedGroups, SignedBatches.phaseGroups, SignedBatches.Slot.group,
      SignedBatches.Phase.children] at member
    rcases member with rfl | rfl | rfl | rfl <;> rfl
  have everyOrder (batch : List (List Term)) (permuted : batch.Perm sorted) :
      «delete/2» dispatch root (array (paths batch)) = .ok output := by
    have explicitPermutation : batch.Perm [leftNegative, rightNegative, leftPositive, rightPositive] := permuted
    have prepared : Elixir.BeamJQ.ObjectDeletion.«prepare/2» (paths batch) (.integer 10000) =
        .ok (.atom "fallback") := by
      open Elixir.BeamJQ.ObjectDeletion in
      cases_four_permutation batch using explicitPermutation <;>
        simp [leftNegative, rightNegative, leftPositive, rightPositive, zero, one, paths, Term.list,
          «prepare/2», «prepare/3», «normalize_path/2», «normalize_keys/1», «selector/1», «integer_selector/1»,
          «is_list/1», «length/1», «=</2_integers», «>=/2_integers», «is_integer/1», Term.true, Term.false,
          wrappedHalf, «insert/2», Elixir.Map.«get/3», Erlang.maps.«put/3», Term.mapPut, Term.getMapKeys] <;> rfl
    have unordered : Elixir.BeamJQ.PathOrder.«ordered_values?/1» (paths batch) = .ok Term.false := by
      open Elixir.BeamJQ.PathOrder in
      cases_four_permutation batch using explicitPermutation <;>
        simp [leftNegative, rightNegative, leftPositive, rightPositive, zero, one, paths, Term.list,
          «ordered_values?/1», «ordered_value?/1», «is_list/1», «is_number/1», «is_binary/1», «is_boolean/1»,
          «==/2», Term.true, Term.false, wrappedHalf]
    have ordered : Elixir.BeamJQ.PathOrder.«sort/1» dispatch (paths batch) = .ok (paths sorted) :=
      sorts_four_signed_paths depth batch (-3) (-1) 0 2 [wrappedHalf] [zero] [one] [one]
        (by decide) (by decide) (by decide) permuted unordered
    have removed : «delete_mixed/2» dispatch root (paths batch) = .ok output :=
      SignedBatches.deletes_ieee_permuted_singletons depth batch slots permuted onePath
        (paths sorted) unordered ordered valid within
    exact delete_after_prepare_fallback dispatch root (paths batch) output prepared removed
  have permuted : input.Perm sorted := by
    exact ((List.Perm.swap rightNegative rightPositive [leftPositive]).trans
      ((List.Perm.swap leftPositive rightPositive []).cons rightNegative)).cons leftNegative
  have actual := everyOrder input permuted
  unfold Lynx.apply «deletes_two_unsorted_signed_aliases:ensures/5»
  change («delete/2» dispatch root (array (paths input)) >>= _) = _
  rw [actual, Lynx.Except.ok_bind, without_zero, Lynx.Except.ok_bind, without_one, Lynx.Except.ok_bind,
    without_zero, Lynx.Except.ok_bind, without_one, Lynx.Except.ok_bind]
  simp [«=:=/2», output, deleted, arr, array, leftShift, rightShift, Term.true]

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
    simp [«put/3», «put_index/3», «write_index/2», «write_position/1», index_one, index_neg_one, «is_number/1»,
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

theorem deletes_full_ieee_slice (depth : Nat) (items suppliedSize : Term)
    (required : «deletes_full_ieee_slice:requires/2» items suppliedSize = .ok Term.true) :
    Lynx.apply «deletes_full_ieee_slice:ensures/2» Erlang.program.fun_table depth items suppliedSize = .ok Term.true := by
  unfold «deletes_full_ieee_slice:requires/2» at required
  obtain ⟨size, measured, _⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  obtain ⟨values, rfl, rfl⟩ := decoded_array measured
  let dispatch := Dispatcher.ofTable Erlang.program.fun_table depth
  let key := sliceKey negInf nan
  let root := arr values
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
      have resolved : «deletion_span/3» key (Term.list values) (.integer values.length) =
          .ok (ok (span 0 values.length)) := by
        unfold «deletion_span/3»
        change («slice_range/2» (.integer values.length) (sliceKey negInf nan) >>= _) = _
        rw [full_bound_slice]
        rfl
      apply deletes_from_array values [] [key] (Term.list [span 0 values.length])
      · simp [«deletion_spans/4», resolved, ok]
      · exact discard_full_range values
      · simp
  change («slice_key/2» negInf nan >>= fun key =>
      «delete/2» dispatch root (array (paths [[key]])) >>= fun actual => «=:=/2» actual output) = _
  rw [make_slice_key, Lynx.Except.ok_bind, delete_via_fallback dispatch root batch batch output prepared ordered removed,
    Lynx.Except.ok_bind]
  simp [«=:=/2»]

theorem deletes_ieee_aliases (depth : Nat) (unrelated inner suppliedSize : Term)
    (required : «deletes_ieee_aliases:requires/3» unrelated inner suppliedSize = .ok Term.true) :
    Lynx.apply «deletes_ieee_aliases:ensures/3» Erlang.program.fun_table depth unrelated inner suppliedSize = .ok Term.true := by
  unfold «deletes_ieee_aliases:requires/3» at required
  obtain ⟨size, measured, _⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  obtain ⟨values, rfl, rfl⟩ := decoded_array measured
  let dispatch := Dispatcher.ofTable Erlang.program.fun_table depth
  let zero := Term.integer 0
  let one := Term.integer 1
  let minusOne := Term.integer (-1)
  let before := arr values
  let afterFirst := values.eraseIdx 0
  let afterBoth := afterFirst.eraseIdx 1
  let intermediate := arr afterFirst
  let final := arr afterBoth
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
  have dropFirst : «delete_keys/2» before (Term.list [zero]) = .ok (ok intermediate) :=
    deletes_slot values 0 (span_zero _ _)
  have dropSecond : «delete_keys/2» intermediate (Term.list [one]) = .ok (ok final) :=
    deletes_slot afterFirst 1 (span_one _ _)
  have dropOuter : «delete_keys/2» (arr [unrelated, final]) (Term.list [nan, negInf, zero, posInf]) =
      .ok (ok (arr [final])) := by
    apply deletes_from_array [unrelated, final] [final] _ (Term.list [span 0 1])
    · simp [«deletion_spans/4», nan, negInf, posInf, zero, skip_special, span_zero, ok]
    · exact discard_index [unrelated, final] 0
    · simp
  have childFirst := edits_array_child root minusOne zero
    (Term.list values) intermediate (arr [unrelated, intermediate]) readFirst dropFirst writeFirst
  have childSecond := edits_array_child (arr [unrelated, intermediate]) one one
    (Term.list afterFirst) final (arr [unrelated, final]) readSecond dropSecond writeSecond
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
  have actual := delete_via_fallback dispatch root input _ output prepared order removed
  unfold Lynx.apply «deletes_ieee_aliases:ensures/3»
  change («delete/2» dispatch root (array input) >>= _) = _
  rw [actual, Lynx.Except.ok_bind]
  rw [without_zero values, Lynx.Except.ok_bind, without_one, Lynx.Except.ok_bind]
  simp [«=:=/2», output, deleted, arr, array, final, afterBoth, afterFirst, Term.true]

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

private theorem slice_is_read (values : List Term) :
    «access/2» (arr values) (sliceKey nan posInf) = .ok (ok (arr values)) := by
  have ⟨fields, shape⟩ : ∃ fields, sliceKey nan posInf = .map fields := ⟨_, rfl⟩
  have bounds := nested_bound_slice values.length
  rw [shape] at bounds ⊢
  cases values <;>
    (conv => lhs; unfold «access/2» arr array) <;>
    simp [«access/2», arr, array, ok,
      «is_list/1», «is_map/1», «is_number/1», «is_binary/1», «is_tuple/1», Term.true, Term.false]
  all_goals
    rw [array_length, Lynx.Except.ok_bind, bounds, Lynx.Except.ok_bind]
    change (Elixir.BeamJQ.ArrayDeletion.«slice/3» (Term.list _) (.integer 0) (.integer _) >>= _) = _
    rw [slice_full]
    rfl

private theorem slice_is_written (values replacement : List Term) :
    «put/3» (arr values) (sliceKey nan posInf) (arr replacement) = .ok (ok (arr replacement)) := by
  have ⟨fields, shape⟩ : ∃ fields, sliceKey nan posInf = .map fields := ⟨_, rfl⟩
  have bounds := nested_bound_slice values.length
  rw [shape] at bounds ⊢
  cases values <;>
    (conv => lhs; unfold «put/3» arr array) <;>
    simp [«put/3», arr, array, ok, «items/1», «==/2», «=:=/2»,
      «is_list/1», «is_map/1», «is_number/1», «is_binary/1», «is_tuple/1», Term.true, Term.false]
  all_goals
    rw [array_length, Lynx.Except.ok_bind, bounds, Lynx.Except.ok_bind]
    change (Elixir.BeamJQ.ArrayDeletion.«splice/4» (Term.list _) (.integer 0) (.integer _)
      (Term.list replacement) >>= _) = _
    rw [splice_full]
    rfl

theorem deletes_inside_ieee_slice (depth : Nat) (items suppliedSize : Term)
    (required : «deletes_inside_ieee_slice:requires/2» items suppliedSize = .ok Term.true) :
    Lynx.apply «deletes_inside_ieee_slice:ensures/2» Erlang.program.fun_table depth items suppliedSize = .ok Term.true := by
  unfold «deletes_inside_ieee_slice:requires/2» at required
  obtain ⟨size, measured, _⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  obtain ⟨values, rfl, rfl⟩ := decoded_array measured
  let dispatch := Dispatcher.ofTable Erlang.program.fun_table depth
  let key := sliceKey nan posInf
  let afterInner := values.eraseIdx 1
  let afterBoth := afterInner.eraseIdx 2
  let root := arr values
  let edited := arr afterInner
  let output := deleted (arr afterBoth)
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
  have dropInner : «delete_keys/2» root (Term.list [one]) = .ok (ok edited) :=
    deletes_slot values 1 (span_one _ _)
  have dropOuter : «delete_keys/2» edited (Term.list [nan, two]) = .ok (ok (arr afterBoth)) := by
    apply deletes_from_array afterInner afterBoth _ (Term.list [span 2 3])
    · simp [«deletion_spans/4», nan, two, skip_special, span_two, ok]
    · exact discard_index afterInner 2
    · simp
  have read : «access/2» root key = .ok (ok root) := slice_is_read values
  have write : «put/3» root key edited = .ok (ok edited) := slice_is_written values afterInner
  have child := edits_array_child root key one
    (Term.list values) edited edited read dropInner write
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
  have actual := delete_via_fallback dispatch root input _ output prepared ordered removed
  unfold Lynx.apply «deletes_inside_ieee_slice:ensures/2»
  rw [make_slice_key, Lynx.Except.ok_bind]
  change («delete/2» dispatch root (array input) >>= _) = _
  rw [actual, Lynx.Except.ok_bind]
  rw [without_one values, Lynx.Except.ok_bind, without_two, Lynx.Except.ok_bind]
  simp [«=:=/2», output, deleted, arr, array, afterBoth, afterInner, Term.true]

private def negativeHalf : Term.FiniteFloat := ⟨true, 1022, 0⟩
private def halfKey : Term := .tuple #[.atom "number", .float negativeHalf]

private theorem double_half :
    Elixir.BeamJQ.Number.«double/1» halfKey = .ok (.float negativeHalf) := by
  unfold Elixir.BeamJQ.Number.«double/1» halfKey
  rfl

private theorem half_index : «index/1» halfKey = .ok (.integer 0) := by
  unfold «index/1»
  change (Elixir.BeamJQ.Number.«double/1» halfKey >>= _) = _
  rw [double_half, Lynx.Except.ok_bind]
  have truncates : «trunc/1» (.float negativeHalf) = .ok (.integer 0) := by
    have rational : negativeHalf.toRat = -(1/2 : Rat) := by decide +kernel
    simp [«trunc/1», rational]
    decide +kernel
  change («trunc/1» (.float negativeHalf) >>= _) = _
  rw [truncates]
  rfl

private theorem zero_index : «index/1» (.integer 0) = .ok (.integer 0) :=
  bounded_integer_index 0 (by decide) (by decide)

private theorem head_access (head : Term) (siblings : List Term) (selector : Term)
    (aliasKey : selector = halfKey ∨ selector = .integer 0) :
    «access/2» (arr (head :: siblings)) selector = .ok (ok head) := by
  have halfIndex := half_index
  unfold halfKey at halfIndex
  rcases aliasKey with rfl | rfl <;>
    (conv => lhs; unfold «access/2» arr array) <;>
    simp [«access/2», halfIndex, zero_index, halfKey, «is_number/1», «is_list/1», «is_tuple/1»,
      «tuple_size/1», «==/2», «element/2», «array_at/2», «array_at_position/2», «</2_integers»,
      Term.true, Term.false, ok]
  all_goals rfl

private theorem head_write (head value : Term) (siblings : List Term) (selector : Term)
    (aliasKey : selector = halfKey ∨ selector = .integer 0) :
    «put/3» (arr (head :: siblings)) selector value = .ok (ok (arr (value :: siblings))) := by
  have upper : compare (0 : Int) 536870911 = .lt := by decide +kernel
  have hasHead : (0 : Int) < (siblings.length : Int) + 1 := by omega
  have halfIndex := half_index
  unfold halfKey at halfIndex
  rcases aliasKey with rfl | rfl <;>
    (conv => lhs; unfold «put/3» arr array) <;>
    simp [«put/3», «put_index/3», «write_index/2», «write_position/1», halfKey, halfIndex, zero_index, «is_number/1», «is_list/1»,
      «is_map/1», «==/2», «=:=/2», «is_integer/1», «normalize_index/2», «is_tuple/1», «tuple_size/1»,
      «element/2», Elixir.BeamJQ.ArrayDeletion.«position/2», «</2_integers», «>/2»,
      arr, array, ok, Term.true, Term.false, Elixir.List.«replace_at/3», Elixir.List.«do_replace_at/3»,
      upper]
  all_goals
    rw [array_length, Lynx.Except.ok_bind]
    simp [«</2_integers», hasHead, Term.true, Term.list]

private theorem float_order_distinct (x y : Term.FiniteFloat) (ordering : Ordering)
    (comparison : Term.compare (Term.fuel (.float x) (.float y)) (.float x) (.float y) = ordering)
    (different : ordering ≠ .eq) :
    Elixir.BeamJQ.Number.«order/2» (.float x) (.float y) =
      .ok (.atom (if ordering = .lt then "lt" else "gt")) := by
  unfold Elixir.BeamJQ.Number.«order/2»
  change Lynx.Except.guard («==/2» (.float x) (.float y)) _
    (fun _ => Lynx.Except.guard («</2» (.float x) (.float y)) _ _) = _
  have unequal : «==/2» (.float x) (.float y) = .ok Term.false := by
    simp [«==/2», Term.equal_eq_decide, comparison, different, Term.false]
  rw [unequal, Lynx.Except.guard_ok]
  change Lynx.Except.guard («</2» (.float x) (.float y)) _ _ = _
  cases ordering <;> simp_all [«</2», Term.true, Term.false]

private theorem numeric_zero_half (depth : Term) :
    Elixir.BeamJQ.Comparison.«compare/4» (.integer 0) halfKey depth (.atom "unbounded") =
      .ok (.atom "gt") := by
  rw [numeric_key_compare _ _ _ (rank_integer 0) (by rfl)]
  unfold Elixir.BeamJQ.Number.«compare/2»
  change (Elixir.BeamJQ.Number.«double/1» (.integer 0) >>= fun zero =>
    Elixir.BeamJQ.Number.«double/1» halfKey >>= fun half =>
      Elixir.BeamJQ.Number.«order/2» zero half) = _
  rw [double_zero, Lynx.Except.ok_bind, double_half, Lynx.Except.ok_bind]
  exact float_order_distinct _ _ .gt (by rw [Term.compare_step]; decide +kernel) (by decide)

private theorem numeric_half_zero (depth : Term) :
    Elixir.BeamJQ.Comparison.«compare/4» halfKey (.integer 0) depth (.atom "unbounded") =
      .ok (.atom "lt") := by
  rw [numeric_key_compare _ _ _ (by rfl) (rank_integer 0)]
  unfold Elixir.BeamJQ.Number.«compare/2»
  change (Elixir.BeamJQ.Number.«double/1» halfKey >>= fun half =>
    Elixir.BeamJQ.Number.«double/1» (.integer 0) >>= fun zero =>
      Elixir.BeamJQ.Number.«order/2» half zero) = _
  rw [double_half, Lynx.Except.ok_bind, double_zero, Lynx.Except.ok_bind]
  exact float_order_distinct _ _ .lt (by rw [Term.compare_step]; decide +kernel) (by decide)

private theorem numeric_half_nan (depth : Term) :
    Elixir.BeamJQ.Comparison.«compare/4» halfKey nan depth (.atom "unbounded") = .ok (.atom "gt") := by
  rw [numeric_key_compare halfKey nan depth (by rfl) (rank_special "nan")]
  unfold Elixir.BeamJQ.Number.«compare/2»
  change (Elixir.BeamJQ.Number.«double/1» halfKey >>= fun half =>
    Elixir.BeamJQ.Number.«double/1» (special "nan") >>= fun notNumber =>
      Elixir.BeamJQ.Number.«order/2» half notNumber) = _
  rw [double_half, Lynx.Except.ok_bind, double_special]
  rfl

private theorem numeric_nan_half (depth : Term) :
    Elixir.BeamJQ.Comparison.«compare/4» nan halfKey depth (.atom "unbounded") = .ok (.atom "lt") := by
  rw [numeric_key_compare nan halfKey depth (rank_special "nan") (by rfl)]
  unfold Elixir.BeamJQ.Number.«compare/2»
  change (Elixir.BeamJQ.Number.«double/1» (special "nan") >>= fun notNumber =>
    Elixir.BeamJQ.Number.«double/1» halfKey >>= fun half =>
      Elixir.BeamJQ.Number.«order/2» notNumber half) = _
  rw [double_special, Lynx.Except.ok_bind, double_half]
  rfl

private theorem skips_nan_child (items : List Term) (children : Term) :
    «delete_child/3» (arr items) nan children =
      .ok (.tuple #[.atom "ok", arr items, Term.false]) := by
  have ignores : «access/2» (arr items) nan = .ok (ok (.atom "nil")) := by
    conv => lhs; unfold «access/2» arr array
    cases items <;> unfold «access/2»
    all_goals
      change («index/1» nan >>= _) = _
      have nanIndex : «index/1» nan = .ok (.atom "nan") := by
        unfold «index/1»
        change (Elixir.BeamJQ.Number.«double/1» (special "nan") >>= _) = _
        rw [double_special]
        rfl
      rw [nanIndex]
      rfl
  unfold «delete_child/3»
  rw [ignores]
  rfl

theorem deletes_ieee_fractional_aliases (depth : Nat) (inner siblings innerLength siblingCount : Term)
    (required : «deletes_ieee_fractional_aliases:requires/4» inner siblings innerLength siblingCount = .ok Term.true) :
    Lynx.apply «deletes_ieee_fractional_aliases:ensures/4» Erlang.program.fun_table depth inner siblings innerLength siblingCount =
      .ok Term.true := by
  unfold «deletes_ieee_fractional_aliases:requires/4» at required
  obtain ⟨innerSize, innerMeasured, checked⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  obtain ⟨_, siblingsOk⟩ := (Lynx.Except.andAlso_eq_true _ _ _).mp checked
  obtain ⟨outerSize, outerMeasured, _⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp siblingsOk
  obtain ⟨items, rfl, rfl⟩ := decoded_array innerMeasured
  obtain ⟨siblings, rfl, rfl⟩ := decoded_array outerMeasured
  let dispatch := Dispatcher.ofTable Erlang.program.fun_table depth
  let before := arr items
  let afterFirst := items.eraseIdx 0
  let afterBoth := afterFirst.eraseIdx 1
  let intermediate := arr afterFirst
  let final := arr afterBoth
  let root := arr (before :: siblings)
  let output := deleted (arr (final :: siblings))
  let zero := Term.integer 0
  let one := Term.integer 1
  let input := paths [[zero, one], [halfKey, zero], [nan, zero]]
  let sorted := [[nan, zero], [halfKey, zero], [zero, one]]
  have prepared : Elixir.BeamJQ.ObjectDeletion.«prepare/2» input (.integer 10000) = .ok (.atom "fallback") := by
    open Elixir.BeamJQ.ObjectDeletion in
    simp [input, paths, zero, one, Term.list, «prepare/2», «prepare/3», «normalize_path/2»,
      «normalize_keys/1», «selector/1», «integer_selector/1», «is_list/1», «length/1»,
      «=</2_integers», «>=/2_integers», «is_integer/1», Term.true, Term.false, halfKey,
      «insert/2», Elixir.Map.«get/3», Term.getMapKeys, Erlang.maps.«put/3»]
  have ordered : Elixir.BeamJQ.PathOrder.«sort/1» dispatch input = .ok (paths sorted) := by
    open Elixir.BeamJQ.PathOrder in
    have wrapped : «ordered_value?/1» halfKey = .ok Term.false := by unfold «ordered_value?/1» halfKey; rfl
    open Elixir.BeamJQ.PathOrder in
    have fallback : «ordered_values?/1» input = .ok Term.false := by
      simp [input, paths, zero, one, Term.list, «ordered_values?/1», «ordered_value?/1», «is_list/1»,
        «is_number/1», Term.true, wrapped]
    open Elixir.BeamJQ.PathOrder in
    unfold «sort/1»
    rw [fallback]
    change Erlang.lists.«sort/2» (Dispatcher.ofTable Erlang.program.fun_table depth)
      (.function false "Elixir.BeamJQ.PathOrder" "before?" 2 #[]) input = _
    have zeroAfterHalf := before_gt (x := zero) (y := halfKey) [one] [zero] (numeric_zero_half (.integer 1))
    have halfAfterNan := before_gt (x := halfKey) (y := nan) [zero] [zero] (numeric_half_nan (.integer 1))
    open Erlang.lists in
    simp only [input, sorted, paths, Term.list, List.map_cons, List.map_nil, «sort/2», «fsplit_2/6»,
      «fmergel/4», Erlang.program.«Elixir.BeamJQ.PathOrder:before?/2».pure, zeroAfterHalf,
      halfAfterNan, Lynx.Except.ok_bind, Lynx.Except.pure_eq_ok, Term.false]
  have groupNan : «same_deletion_group?/2» nan halfKey = .ok Term.false :=
    quoted_keys_differ (.inl rfl) (.inl (numeric_nan_half (.integer 0)))
  have groupHalf : «same_deletion_group?/2» halfKey zero = .ok Term.false :=
    quoted_keys_differ (.inl rfl) (.inl (numeric_half_zero (.integer 0)))
  have skipped := skips_nan_child (before :: siblings) (paths [[zero]])
  have firstEdit := edits_array_child root halfKey zero (Term.list items) intermediate (arr (intermediate :: siblings))
    (head_access before siblings halfKey (.inl rfl))
    (deletes_slot items 0 (span_zero _ _))
    (head_write before intermediate siblings halfKey (.inl rfl))
  have nextEdit := edits_array_child (arr (intermediate :: siblings)) zero one (Term.list afterFirst) final
    (arr (final :: siblings))
    (head_access intermediate siblings zero (.inr rfl))
    (deletes_slot afterFirst 1 (span_one _ _))
    (head_write intermediate final siblings zero (.inr rfl))
  simp only [root, paths, List.map_cons, List.map_nil, Term.list] at skipped firstEdit nextEdit
  have removed : «delete_sorted/2» root (paths sorted) = .ok output := by
    apply run_validated
    · simp [sorted, paths, Term.list, «validate_paths/2», «validate_depth/1», «items/1», «length/1»,
        «is_list/1», «=</2_integers», Erlang.lists.«reverse/2», Term.true, ok]
    · simp [sorted, root, paths, Term.list, «traverse_deletion/2», «delete_groups/4»,
        «take_deletion_group/3», «delete_keys/2», Erlang.lists.«reverse/2», Term.false, groupNan,
        groupHalf, skipped, firstEdit, nextEdit, deleted, Term.true, Term.isMember]
      rfl
  have actual := delete_via_fallback dispatch root input _ output prepared ordered removed
  unfold Lynx.apply «deletes_ieee_fractional_aliases:ensures/4»
  change («delete/2» dispatch root (array input) >>= _) = _
  rw [actual, Lynx.Except.ok_bind]
  rw [without_zero items, Lynx.Except.ok_bind, without_one, Lynx.Except.ok_bind]
  simp [«=:=/2», output, deleted, arr, array, final, afterBoth, afterFirst, Term.true]

private theorem nan_before_one (depth : Term) :
    Elixir.BeamJQ.Comparison.«compare/4» nan (.integer 1) depth (.atom "unbounded") = .ok (.atom "lt") :=
  (numeric_wrap_int "nan" 1 depth double_one).trans (by rfl)

private theorem nan_descendant_sorts_first (position : Int) :
    Elixir.BeamJQ.PathOrder.«before?/2»
      (Term.list [.integer position, nan, .integer 0]) (Term.list [.integer position, .integer 1]) =
      .ok Term.true := by
  have heads : Elixir.BeamJQ.Comparison.«compare/4» (.integer position) (.integer position)
      (.integer 1) (.atom "unbounded") = .ok (.atom "eq") := by
    simpa using numeric_ints position position (.integer 1)
  have next : Elixir.BeamJQ.Comparison.«compare_arrays/4» (Term.list [nan, .integer 0])
      (Term.list [.integer 1]) (.integer 1) (.atom "unbounded") = .ok (.atom "lt") := by
    unfold Elixir.BeamJQ.Comparison.«compare_arrays/4»
    rw [nan_before_one, Lynx.Except.ok_bind]
    rfl
  have compared : Elixir.BeamJQ.Comparison.«compare_arrays/4»
      (Term.list [.integer position, nan, .integer 0]) (Term.list [.integer position, .integer 1])
      (.integer 1) (.atom "unbounded") = .ok (.atom "lt") := by
    unfold Elixir.BeamJQ.Comparison.«compare_arrays/4»
    rw [heads, Lynx.Except.ok_bind]
    exact next
  rw [before_from_elements _ _ _ compared]
  rfl

private theorem signed_batch_sort (depth : Nat) (position reverse : Int) (negativeFirst : reverse < position) :
    Elixir.BeamJQ.PathOrder.«sort/1» (Dispatcher.ofTable Erlang.program.fun_table depth)
      (paths [[.integer position, nan, .integer 0], [.integer position, .integer 1], [.integer reverse, .integer 0]]) =
      .ok (paths [[.integer reverse, .integer 0], [.integer position, nan, .integer 0], [.integer position, .integer 1]]) := by
  let forward := Term.integer position
  let backward := Term.integer reverse
  let zero := Term.integer 0
  let one := Term.integer 1
  let batch := paths [[forward, nan, zero], [forward, one], [backward, zero]]
  have fallback : Elixir.BeamJQ.PathOrder.«ordered_values?/1» batch = .ok Term.false := by
    open Elixir.BeamJQ.PathOrder in
    simp [batch, paths, forward, nan, Term.list, «ordered_values?/1», «ordered_value?/1»,
      «is_list/1», «is_number/1», Term.true, wrapped_key "nan"]
  change Elixir.BeamJQ.PathOrder.«sort/1» _ batch = _
  unfold Elixir.BeamJQ.PathOrder.«sort/1»
  rw [fallback]
  change Erlang.lists.«sort/2» (Dispatcher.ofTable Erlang.program.fun_table depth)
    (.function false "Elixir.BeamJQ.PathOrder" "before?" 2 #[]) batch = _
  have forwardAfterBackward :
      Elixir.BeamJQ.Comparison.«compare/4» forward backward (.integer 1) (.atom "unbounded") =
          .ok (.atom "gt") := by
    have different : position ≠ reverse := by omega
    have notBefore : ¬ position < reverse := by omega
    simpa [different, notBefore, forward, backward] using numeric_ints position reverse (.integer 1)
  have forwardDescendant := before_gt (x := forward) (y := backward) [nan, zero] [zero] forwardAfterBackward
  have forwardTerminal := before_gt (x := forward) (y := backward) [one] [zero] forwardAfterBackward
  have nanFirst : Elixir.BeamJQ.PathOrder.«before?/2»
      (Term.list [forward, nan, zero]) (Term.list [forward, one]) = .ok Term.true :=
    nan_descendant_sorts_first position
  open Erlang.lists in
  simp only [batch, paths, List.map_cons, List.map_nil, Term.list, «sort/2», «fsplit_1/6», «rfmergel/4»,
    «fmergel/4», «reverse/2», Erlang.program.«Elixir.BeamJQ.PathOrder:before?/2».pure,
    nanFirst, forwardDescendant, forwardTerminal, Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
    Term.true, Term.false]
  rfl

private theorem walk_after_nan (items : List Term) :
    «traverse_deletion/2» (arr items) (paths [[nan, .integer 0], [.integer 1]]) =
      .ok (deleted (arr (items.eraseIdx 1))) := by
  have skips := skips_nan_child items (paths [[.integer 0]])
  have removes : «delete_keys/2» (arr items) (Term.list [.integer 1]) =
      .ok (ok (arr (items.eraseIdx 1))) := deletes_slot items 1 (span_one _ _)
  have separate : «same_deletion_group?/2» nan (.integer 1) = .ok Term.false :=
    quoted_keys_differ (.inl rfl) (.inl (nan_before_one (.integer 0)))
  simp only [paths, List.map_cons, List.map_nil, Term.list] at skips
  simp only [Term.list] at removes
  simp [paths, Term.list, «traverse_deletion/2», «delete_groups/4», «take_deletion_group/3»,
    Erlang.lists.«reverse/2», Term.false, Term.isMember, separate, skips, removes, ok, deleted]
  rfl

theorem deletes_signed_aliases (depth : Nat) (preceding inner suffix position trailing innerLength : Term)
    (required : «deletes_signed_aliases:requires/6» preceding inner suffix position trailing innerLength =
      .ok Term.true) :
    Lynx.apply «deletes_signed_aliases:ensures/6» Erlang.program.fun_table depth preceding inner suffix
      position trailing innerLength = .ok Term.true := by
  unfold «deletes_signed_aliases:requires/6» at required
  obtain ⟨prefixLength, measuredPrefix, accepted⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  simp only [Term.true, Lynx.Except.andAlso_eq_true] at accepted
  obtain ⟨⟨⟨⟨positiveIs, suffixCheck⟩, innerCheck⟩, positionLimit⟩, trailingLimit⟩ := accepted
  obtain ⟨suffixLength, measuredSuffix, trailingIs⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp suffixCheck
  obtain ⟨lengthInner, measuredInner, _⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp innerCheck
  obtain ⟨left, rfl, rfl⟩ := decoded_array measuredPrefix
  obtain ⟨right, rfl, rfl⟩ := decoded_array measuredSuffix
  obtain ⟨items, rfl, rfl⟩ := decoded_array measuredInner
  have positiveValue : position = .integer left.length := by
    simpa [«=:=/2», Term.equalExact_eq_decide, Term.true, Term.false] using positiveIs
  have trailingValue : trailing = .integer right.length := by
    simpa [«=:=/2», Term.equalExact_eq_decide, Term.true, Term.false] using trailingIs
  subst position trailing
  have writeLimit : (left.length : Int) ≤ 536870911 := by
    simpa [«=</2_integers», Term.true, Term.false] using positionLimit
  have limit : left.length ≤ 536870911 := by omega
  have trailingBound : (right.length : Int) ≤ 2147483647 := by
    simpa [«=</2_integers», Term.true, Term.false] using trailingLimit
  let positive : Int := left.length
  let negative : Int := -((right.length : Int) + 1)
  have negativeFirst : negative < positive := by dsimp [negative, positive]; omega
  let dispatch := Dispatcher.ofTable Erlang.program.fun_table depth
  let zero := Term.integer 0
  let one := Term.integer 1
  let forward := Term.integer positive
  let backward := Term.integer negative
  let before := arr items
  let afterFirst := items.eraseIdx 0
  let afterBoth := afterFirst.eraseIdx 1
  let intermediate := arr afterFirst
  let final := arr afterBoth
  let root := arr (left ++ before :: right)
  let output := deleted (arr (left ++ final :: right))
  let input := paths [[forward, nan, zero], [forward, one], [backward, zero]]
  let sorted := [[backward, zero], [forward, nan, zero], [forward, one]]
  have prepared : Elixir.BeamJQ.ObjectDeletion.«prepare/2» input (.integer 10000) = .ok (.atom "fallback") := by
    open Elixir.BeamJQ.ObjectDeletion in
    have low : -2147483648 ≤ positive := by dsimp [positive]; omega
    have high : positive ≤ 2147483647 := by dsimp [positive]; omega
    open Elixir.BeamJQ.ObjectDeletion in
    simp [input, paths, forward, Term.list, «prepare/2», «prepare/3», «normalize_path/2»,
      «normalize_keys/1», «selector/1», «integer_selector/1», «is_list/1», «length/1»,
      «=</2_integers», «>=/2_integers», «is_integer/1», low, high, Term.true, Term.false, nan, special]
  have ordered : Elixir.BeamJQ.PathOrder.«sort/1» dispatch input = .ok (paths sorted) :=
    signed_batch_sort depth positive negative negativeFirst
  let negativePaths : SignedBatches.Descendants := ⟨⟨zero, []⟩, []⟩
  let nonnegativePaths : SignedBatches.Descendants := ⟨⟨nan, [zero]⟩, [⟨one, []⟩]⟩
  have negativeRun : SignedBatches.LocalEdit before negativePaths intermediate true := by
    refine .write (changed := true) (by simp [before, arr, array]) ?_
    change «traverse_deletion/2» before (paths [[zero]]) = .ok (deleted intermediate)
    exact removes_terminal (Term.list items) zero intermediate (deletes_slot items 0 (span_zero _ _))
  have nonnegativeRun : SignedBatches.LocalEdit intermediate nonnegativePaths final true := by
    refine .write (changed := true) (by simp [intermediate, arr, array]) ?_
    change «traverse_deletion/2» intermediate (paths [[nan, zero], [one]]) = .ok (deleted final)
    exact walk_after_nan afterFirst
  have within : ∀ path ∈ SignedBatches.batchPaths
      [⟨negative, negativePaths⟩, ⟨positive, nonnegativePaths⟩], path.length ≤ 10000 := by
    intro path member
    simp only [SignedBatches.batchPaths, SignedBatches.Group.paths, SignedBatches.Descendant.keys,
      negativePaths, nonnegativePaths, List.map_nil, List.map_cons, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> simp
  have removed : «delete_sorted/2» root (paths sorted) = .ok output := by
    have result := SignedBatches.deletes_single_signed_slot left right before intermediate final
      negativePaths nonnegativePaths true true limit (by omega) negativeRun nonnegativeRun within
    exact result
  have actual := delete_via_fallback dispatch root input _ output prepared ordered removed
  unfold Lynx.apply «deletes_signed_aliases:ensures/6»
  have inputAppend : «++/2» (Term.list left) (.cons before (Term.list right)) =
      .ok (Term.list (left ++ before :: right)) := append_array_items left (before :: right)
  unfold before arr array at inputAppend
  rw [inputAppend, Lynx.Except.ok_bind]
  simp only [«+/2_integers», «-/1», Lynx.Except.ok_bind]
  change («delete/2» dispatch root (array input) >>= _) = _
  rw [actual, Lynx.Except.ok_bind, without_zero items, Lynx.Except.ok_bind, without_one, Lynx.Except.ok_bind]
  have outputAppend : «++/2» (Term.list left) (.cons final (Term.list right)) =
      .ok (Term.list (left ++ final :: right)) := append_array_items left (final :: right)
  unfold final afterBoth afterFirst arr array at outputAppend
  rw [outputAppend, Lynx.Except.ok_bind]
  simp [output, deleted, arr, array, final, afterFirst, afterBoth, «=:=/2»]

end Elixir.BeamJQ.IEEEPathOrderLawsTest
