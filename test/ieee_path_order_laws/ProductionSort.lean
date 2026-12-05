module

public import StableSort
public import NestedComparison
public import Elixir.BeamJQ.Ordering

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Ordering
open Elixir.BeamJQ.IEEEPathOrderLawsTest.Fallback
open Elixir.BeamJQ.ObjectDeletionLawsTest (orderTerm)
open Erlang.erlang Erlang.lists

def sortComparator : Term := .function false "Elixir.BeamJQ.Ordering" "in_order?" 2 #[]

def keyValue (key value : Term) : Term := .tuple #[key, value]
def keyOf : Term → Term
  | .tuple ⟨[key, _]⟩ => key
  | _ => .nil

def valueOf : Term → Term
  | .tuple ⟨[_, value]⟩ => value
  | _ => .nil

def sortable (valid : Term → Prop) (entry : Term) : Prop :=
  ∃ key value, entry = keyValue key value ∧ valid key

def byKeyRank (ranking : Term → Int) (left right : Term) : Prop :=
  ranking (keyOf left) ≤ ranking (keyOf right)

instance (ranking : Term → Int) : DecidableRel (byKeyRank ranking) :=
  fun _ _ => inferInstanceAs (Decidable (_ ≤ (_ : Int)))

def ranked (valid : Term → Prop) (ranking : Term → Int) : Prop :=
  ∀ left right, valid left → valid right →
    Elixir.BeamJQ.Comparison.«compare_bounded/2» left right =
      .ok (orderTerm (compare (ranking left) (ranking right)))

theorem production_order_comparator (depth : Nat) (key other value next : Term) (result : Ordering)
    (ordered : Elixir.BeamJQ.Comparison.«compare_bounded/2» key other = .ok (orderTerm result)) :
    (comparisonDispatch depth).pure sortComparator #[keyValue key value, keyValue other next] =
      .ok (if result = .gt then Term.false else Term.true) := by
  unfold comparisonDispatch sortComparator
  rw [Erlang.program.«Elixir.BeamJQ.Ordering:in_order?/2».pure]
  unfold «in_order?/2»
  change (Elixir.BeamJQ.Comparison.«compare_bounded/2» key other >>= _) = _
  rw [ordered, Lynx.Except.ok_bind]
  cases result <;> rfl

theorem production_sort_respects_rank (depth : Nat) (valid : Term → Prop) (ranking : Term → Int)
    (agrees : ranked valid ranking) :
    stableComparator (comparisonDispatch depth) sortComparator (sortable valid) (byKeyRank ranking) := by
  have compareEntries (a b : Term) (validA : sortable valid a) (validB : sortable valid b) :
      (comparisonDispatch depth).pure sortComparator #[a, b] =
        .ok (if byKeyRank ranking a b then Term.true else Term.false) := by
    obtain ⟨key, value, rfl, ka⟩ := validA
    obtain ⟨other, next, rfl, kb⟩ := validB
    rw [production_order_comparator _ _ _ _ _ _ (agrees _ _ ka kb)]
    simp only [byKeyRank, keyOf, keyValue, Int.compare_eq_gt]
    by_cases step : ranking key ≤ ranking other
    · simp [step, Int.not_lt.mpr step]
    · simp [step, Int.not_le.mp step]
  constructor
  · intro a b ka kb
    rw [compareEntries a b ka kb]
    by_cases step : byKeyRank ranking a b
    · simp [step, Term.true, Term.false]
    · have swapped : byKeyRank ranking b a := Int.le_of_lt (Int.not_le.mp step)
      simp [step, swapped, Term.true, Term.false]
  · intro a b ka kb
    rw [compareEntries a b ka kb]
    by_cases step : byKeyRank ranking a b <;> simp [step, Term.true, Term.false]

def zipEntries (keys values : List Term) : List Term := List.zipWith keyValue keys values

private theorem zip_trims (keys values : List Term) :
    «zip/3» (.list keys) (.list values) (.atom "trim") = .ok (.list (zipEntries keys values)) := by
  induction keys generalizing values with
  | nil => cases values <;> rfl
  | cons key keys ih =>
    cases values with
    | nil => rfl
    | cons value values =>
      unfold «zip/3»
      change («zip/3» (.list keys) (.list values) (.atom "trim") >>= _) = _
      rw [ih]
      rfl

theorem order_by_zips (dispatch : Dispatcher) (keys values : List Term) :
    «order_by/3» dispatch (.atom "sort") (.list values) (.tuple #[.atom "array", .list keys]) =
      «sort_entries/2» dispatch (.atom "sort") (.list (zipEntries keys values)) := by
  cases values <;> unfold «order_by/3»
  all_goals
    change («zip/3» (.list keys) _ (.atom "trim") >>= _) = _
    rw [zip_trims, Lynx.Except.ok_bind]

private theorem collects_paired_values (dispatch : Dispatcher) (valid : Term → Prop) (items : List Term)
    (pairs : ∀ item ∈ items, sortable valid item) :
    «collect/2» dispatch (.atom "sort") (.list items) = .ok (.list (items.map valueOf)) := by
  unfold «collect/2»
  induction items with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨key, value, rfl, _⟩ := pairs entry List.mem_cons_self
    have tail := ih (fun item member => pairs item (List.mem_cons_of_mem _ member))
    change «sorted_values/1» (.list rest) = _ at tail
    unfold «sorted_values/1»
    change («sorted_values/1» (.list rest) >>= _) = _
    rw [tail]
    rfl

def arrayOutput (items : List Term) : Term :=
  .tuple #[.atom "ok", .tuple #[.atom "array", .list items]]

private theorem project_sorted_pairs (depth : Nat) (keys values entries : List Term) (valid : Term → Prop)
    (paired : ∀ item ∈ entries, sortable valid item)
    (sorted : «sort/2» (comparisonDispatch depth) sortComparator (.list (zipEntries keys values)) =
      .ok (.list entries)) :
    «order_by/3» (comparisonDispatch depth) (.atom "sort") (.list values)
      (.tuple #[.atom "array", .list keys]) = .ok (arrayOutput (entries.map valueOf)) := by
  rw [order_by_zips, «sort_entries/2»]
  change Lynx.Except.tryWith («sort/2» (comparisonDispatch depth) sortComparator
    (.list (zipEntries keys values)) >>= _) _ _ = _
  rw [sorted, Lynx.Except.ok_bind, collects_paired_values _ valid _ paired, Lynx.Except.ok_bind]
  rfl

theorem production_sort_by_according_to (depth : Nat) (keys values : List Term) (valid : Term → Prop)
    (before : Relation) [DecidableRel before] (transitive : keyTransitive before)
    (obeys : stableComparator (comparisonDispatch depth) sortComparator (sortable valid) before)
    (paired : ∀ item ∈ zipEntries keys values, sortable valid item)
    (output : Term)
    (sorted : «sort/2» (comparisonDispatch depth) sortComparator (.list (zipEntries keys values)) = .ok output) :
    ∃ entries : List Term,
      entries.Perm (zipEntries keys values) ∧ entries.Pairwise before ∧
      (∀ pivot, entries.filter (tiedTo before pivot) = (zipEntries keys values).filter (tiedTo before pivot)) ∧
      «order_by/3» (comparisonDispatch depth) (.atom "sort") (.list values)
        (.tuple #[.atom "array", .list keys]) = .ok (arrayOutput (entries.map valueOf)) := by
  obtain ⟨entries, rfl, perm, ordered, tied⟩ :=
    otp_sort_stable_ordered_permutation _ _ _ output _ before obeys transitive paired sorted
  refine ⟨entries, perm, ordered, tied, ?_⟩
  have allPairs : ∀ item ∈ entries, sortable valid item :=
    fun item included => paired item (perm.mem_iff.mp included)
  exact project_sorted_pairs depth keys values entries valid allPairs sorted

private theorem zipped_keys_pair_with_values (keys values : List Term) :
    (∀ item ∈ zipEntries keys values, sortable (fun _ => True) item) ∧
    (zipEntries keys values).map valueOf = values.take keys.length := by
  induction keys generalizing values with
  | nil => simp [zipEntries]
  | cons key rest ih =>
    cases values with
    | nil => simp [zipEntries]
    | cons value values =>
      obtain ⟨allPairs, projection⟩ := ih values
      constructor
      · intro item found
        change item ∈ keyValue key value :: zipEntries rest values at found
        rcases List.mem_cons.mp found with rfl | later
        · exact ⟨key, value, rfl, trivial⟩
        · exact allPairs item later
      · change value :: (zipEntries rest values).map valueOf = value :: values.take rest.length
        rw [projection]

/-- Every successful sort keeps the paired values even when its key comparisons disagree. -/
theorem production_sort_by_preserves_values (depth : Nat) (keys values : List Term) (output : Term)
    (sorted : «sort/2» (comparisonDispatch depth) sortComparator (.list (zipEntries keys values)) = .ok output) :
    ∃ result : List Term, result.Perm (values.take keys.length) ∧
      «order_by/3» (comparisonDispatch depth) (.atom "sort") (.list values)
        (.tuple #[.atom "array", .list keys]) = .ok (arrayOutput result) := by
  obtain ⟨allPairs, projection⟩ := zipped_keys_pair_with_values keys values
  obtain ⟨entries, rfl, permutation, _⟩ := otp_sort_orders_and_preserves
    (comparisonDispatch depth) sortComparator (zipEntries keys values) output (sortable (fun _ => True))
    (fun _ _ => True) allPairs (by intros; trivial)
    (by unfold respects; intro a b validA validB; exact ⟨fun _ => trivial, fun _ => trivial⟩) sorted
  have preserves : (entries.map valueOf).Perm (values.take keys.length) := by
    rw [← projection]
    exact permutation.map valueOf
  exact ⟨entries.map valueOf, preserves, project_sorted_pairs depth keys values entries (fun _ => True)
    (fun item found => allPairs item (permutation.mem_iff.mp found)) sorted⟩

theorem production_sort_by_is_stable (depth : Nat) (keys values : List Term) (valid : Term → Prop)
    (ranking : Term → Int) (agrees : ranked valid ranking)
    (paired : ∀ item ∈ zipEntries keys values, sortable valid item)
    (output : Term)
    (sorted : «sort/2» (comparisonDispatch depth) sortComparator (.list (zipEntries keys values)) = .ok output) :
    ∃ entries : List Term,
      entries.Perm (zipEntries keys values) ∧ entries.Pairwise (byKeyRank ranking) ∧
      (∀ pivot, entries.filter (tiedTo (byKeyRank ranking) pivot) =
        (zipEntries keys values).filter (tiedTo (byKeyRank ranking) pivot)) ∧
      «order_by/3» (comparisonDispatch depth) (.atom "sort") (.list values)
        (.tuple #[.atom "array", .list keys]) = .ok (arrayOutput (entries.map valueOf)) :=
  production_sort_by_according_to depth keys values valid (byKeyRank ranking)
    (by intro a b c ab bc; exact Int.le_trans ab bc)
    (production_sort_respects_rank depth valid ranking agrees) paired output sorted

private def nestedKey (n : Int) : ArrayScalar Int := .array false [.null, .number n]
private def sortKey (n : Int) : Term := (nestedKey n).encode integerOrder.encode

private theorem compare_nested_sort_keys (a b : Int) :
    Elixir.BeamJQ.Comparison.«compare_bounded/2» (sortKey a) (sortKey b) = .ok (orderTerm (compare a b)) := by
  unfold Elixir.BeamJQ.Comparison.«compare_bounded/2» sortKey
  have result := nested_comparison_matches integerOrder (nestedKey a) (nestedKey b) 0
  have modeled : referenceCompare integerOrder.compare (nestedKey a) (nestedKey b) 0 =
      some (compare a b) := by
    simp [nestedKey, referenceCompare, referenceArray, ArrayScalar.rank, integerOrder]
    cases compare a b <;> rfl
  rw [modeled] at result
  exact result

theorem sort_by_nested_keys_law (first second third : Term) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «sort_by_keeps_tied_nested_keys_in_input_order:ensures/3»
        Erlang.program.fun_table depth first second third = .ok Term.true := by
  refine ⟨0, fun depth _ => ?_⟩
  let d := comparisonDispatch depth
  let x := keyValue (sortKey 2) first
  let y := keyValue (sortKey 1) second
  let z := keyValue (sortKey 1) third
  have orderXY : d.pure sortComparator #[x, y] = .ok Term.false :=
    production_order_comparator _ _ _ _ _ _ (compare_nested_sort_keys 2 1)
  have orderYZ : d.pure sortComparator #[y, z] = .ok Term.true :=
    production_order_comparator _ _ _ _ _ _ (compare_nested_sort_keys 1 1)
  have orderXZ : d.pure sortComparator #[x, z] = .ok Term.false :=
    production_order_comparator _ _ _ _ _ _ (compare_nested_sort_keys 2 1)
  have arranged : «sort/2» d sortComparator (.list [x, y, z]) = .ok (.list [y, z, x]) := by
    unfold «sort/2»
    change (d.pure sortComparator #[x, y] >>= _) = _
    rw [orderXY, Lynx.Except.ok_bind, «fsplit_2/6».eq_def]
    change (d.pure sortComparator #[y, z] >>= _) = _
    rw [orderYZ, Lynx.Except.ok_bind, orderXZ, Lynx.Except.ok_bind]
    change «fsplit_2/6» d y z sortComparator .nil (.cons x .nil) .nil = _
    rw [«fsplit_2/6».eq_def]
    change «fmergel/4» d (.list [.list [y, z, x]]) .nil sortComparator (.atom "desc") = _
    rw [«fmergel/4».eq_def]
    rfl
  unfold Lynx.apply «sort_by_keeps_tied_nested_keys_in_input_order:ensures/3»
  change («order_by/3» d (.atom "sort") (.list [first, second, third])
    (.tuple #[.atom "array", .list [sortKey 2, sortKey 1, sortKey 1]]) >>= _) = _
  rw [order_by_zips, «sort_entries/2»]
  change Lynx.Except.tryWith («sort/2» d sortComparator (.list [x, y, z]) >>= _) _ _ >>= _ = _
  rw [arranged, Lynx.Except.ok_bind]
  simp [«collect/2», «sorted_values/1», x, y, z, keyValue, «=:=/2»]

end Elixir.BeamJQ.IEEEPathOrderLawsTest
