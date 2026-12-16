module

public import ProductionSort
import all Lynx.Term.Bitstring.Matching

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Dispatcher Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Ordering
open Elixir.BeamJQ.ObjectDeletionLawsTest (orderTerm)
open Elixir.BeamJQ.IEEEPathOrderLawsTest.Fallback
open Erlang.erlang Erlang.lists

def binaryModel (bytes : ByteArray) : ArrayScalar Int := .array true [.binary bytes]

def binaryKey (bytes : ByteArray) : Term := (binaryModel bytes).encode integerOrder.encode

private theorem compare_binary_keys (left right : ByteArray) :
    Elixir.BeamJQ.Comparison.«compare_bounded/2» (binaryKey left) (binaryKey right) =
      .ok (orderTerm (scalarBinaryOrder left right)) := by
  have compared := nested_comparison_matches integerOrder (binaryModel left) (binaryModel right) 0
  have result : referenceCompare integerOrder.compare (binaryModel left) (binaryModel right) 0 =
      some (scalarBinaryOrder left right) := by
    change (match some (scalarBinaryOrder left right) with
      | some Ordering.eq => some Ordering.eq
      | result => result) = _
    cases scalarBinaryOrder left right <;> rfl
  rw [result] at compared
  exact compared

def oneBinaryKey (key : Term) : Prop := ∃ bytes, key = binaryKey bytes

def onlyBinary (key : Term) : Term :=
  match key with
  | .tuple ⟨[.atom "array", .cons value .nil]⟩ => value
  | _ => .nil

def bytesOf (entry : Term) : Term := onlyBinary (keyOf entry)

def entryBinaryOrder (left right : Term) : Ordering :=
  Term.compare ((bytesOf left).fuel (bytesOf right)) (bytesOf left) (bytesOf right)

def binaryBefore (left right : Term) : Prop := (entryBinaryOrder left right).isLE

instance : DecidableRel binaryBefore := fun a b =>
  inferInstanceAs (Decidable ((entryBinaryOrder a b).isLE = true))

private theorem binary_key_callback (depth : Nat) (a b : ByteArray) (value next : Term) :
    (comparisonDispatch depth).pure sortComparator #[keyValue (binaryKey a) value, keyValue (binaryKey b) next] =
      .ok (if (scalarBinaryOrder a b).isLE then Term.true else Term.false) := by
  rw [production_order_comparator _ _ _ _ _ _ (compare_binary_keys a b)]
  cases scalarBinaryOrder a b <;> rfl

private theorem binary_sort_comparator (depth : Nat) :
    stableComparator (comparisonDispatch depth) sortComparator (sortable oneBinaryKey) binaryBefore := by
  have ordered : ∀ a b, sortable oneBinaryKey a → sortable oneBinaryKey b →
      (comparisonDispatch depth).pure sortComparator #[a, b] =
        .ok (if binaryBefore a b then Term.true else Term.false) := by
    intro a b goodA goodB
    obtain ⟨key, value, rfl, bytesA, rfl⟩ := goodA
    obtain ⟨other, next, rfl, bytesB, rfl⟩ := goodB
    exact binary_key_callback depth bytesA bytesB value next
  constructor
  · intro a b goodA goodB
    rw [ordered a b goodA goodB]
    by_cases inOrder : binaryBefore a b
    · simp [inOrder, Term.true, Term.false]
    · have greater : entryBinaryOrder a b = .gt :=
        Classical.not_not.mp (fun unequal => inOrder (Ordering.ne_gt_iff_isLE.mp unequal))
      have reverse := (Term.compare_swap (bytesOf b) (bytesOf a)).trans (congrArg Ordering.swap greater)
      have swapped : binaryBefore b a := by
        unfold binaryBefore entryBinaryOrder
        rw [reverse]
        rfl
      simp [inOrder, swapped, Term.true, Term.false]
  · intro a b goodA goodB
    rw [ordered a b goodA goodB]
    by_cases inOrder : binaryBefore a b <;> simp [inOrder, Term.true, Term.false]

private theorem binary_pairs (keys : List ByteArray) (values : List Term) :
    ∀ item ∈ zipEntries (keys.map binaryKey) values, sortable oneBinaryKey item := by
  induction keys generalizing values with
  | nil => simp [zipEntries]
  | cons bytes rest ih =>
    cases values with
    | nil => simp [zipEntries]
    | cons value values =>
      intro item included
      change item ∈ keyValue (binaryKey bytes) value :: zipEntries (rest.map binaryKey) values at included
      rcases List.mem_cons.mp included with rfl | later
      · exact ⟨_, _, rfl, bytes, rfl⟩
      · exact ih values item later

theorem production_sort_by_binary_keys (depth : Nat) (keys : List ByteArray) (values : List Term)
    (output : Term) (sorted : «sort/2» (comparisonDispatch depth) sortComparator
      (.list (zipEntries (keys.map binaryKey) values)) = .ok output) :
    ∃ entries : List Term,
      entries.Perm (zipEntries (keys.map binaryKey) values) ∧ entries.Pairwise binaryBefore ∧
      (∀ pivot, entries.filter (tiedTo binaryBefore pivot) =
        (zipEntries (keys.map binaryKey) values).filter (tiedTo binaryBefore pivot)) ∧
      «order_by/3» (comparisonDispatch depth) (.atom "sort") (.list values)
        (.tuple #[.atom "array", .list (keys.map binaryKey)]) = .ok (arrayOutput (entries.map valueOf)) :=
  production_sort_by_according_to depth _ values oneBinaryKey binaryBefore
    (by
      intro a b c ab bc
      exact Term.compare_isLE_trans (a := bytesOf a) (b := bytesOf b) (c := bytesOf c) ab bc)
    (binary_sort_comparator depth)
    (binary_pairs keys values) output sorted

private theorem shared_prefix_orders (left right : List Bool) (nonempty : right ≠ []) :
    List.compareLex compare left (left ++ right) = .lt := by
  induction left with
  | nil => cases right <;> simp_all [List.compareLex]
  | cons head tail ih =>
    simpa only [List.cons_append, List.compareLex_cons_cons, Std.ReflCmp.compare_self, Ordering.eq_then] using ih

private theorem binary_prefix (head rest : List UInt8) (nonempty : rest ≠ []) :
    scalarBinaryOrder ⟨head.toArray⟩ ⟨(head ++ rest).toArray⟩ = .lt := by
  unfold scalarBinaryOrder
  rw [Term.compare_step]
  change List.compareLex compare (Term.Bitstring.toBits ⟨head.toArray⟩ 0)
    (Term.Bitstring.toBits ⟨(head ++ rest).toArray⟩ 0) = _
  have headBits := (toBits_append head []).symm
  have empty : Term.Bitstring.toBits ⟨([] : List UInt8).toArray⟩ 0 = [] := rfl
  simp only [List.append_nil, empty] at headBits
  rw [toBits_append, headBits]
  apply shared_prefix_orders
  intro noBits
  have length := Term.Bitstring.toBits_length_aligned ⟨rest.toArray⟩
  rw [noBits] at length
  have emptyRest : rest.length = 0 := by
    simp only [ByteArray.size, List.size_toArray, List.length_nil] at length
    omega
  exact nonempty (List.length_eq_zero_iff.mp emptyRest)

theorem sort_by_binary_keys_law (first second third : Term) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «sort_by_orders_binary_keys_and_preserves_ties:ensures/3»
        Erlang.program.fun_table depth first second third = .ok Term.true := by
  refine ⟨0, fun depth _ => ?_⟩
  let d := comparisonDispatch depth
  let accent : ByteArray := ⟨#[195, 169]⟩
  let extended : ByteArray := ⟨#[195, 169, 0]⟩
  let x := keyValue (binaryKey extended) first
  let y := keyValue (binaryKey accent) second
  let z := keyValue (binaryKey accent) third
  have prefixOrder : scalarBinaryOrder accent extended = .lt := binary_prefix [195, 169] [0] (by simp)
  have extendedOrder : scalarBinaryOrder extended accent = .gt := Term.compare_gt_of_lt prefixOrder
  have sameOrder : scalarBinaryOrder accent accent = .eq := (Term.binary_compare_eq accent accent).mpr rfl
  have xy : d.pure sortComparator #[x, y] = .ok Term.false := by
    rw [binary_key_callback, extendedOrder]
    rfl
  have yz : d.pure sortComparator #[y, z] = .ok Term.true := by
    rw [binary_key_callback, sameOrder]
    rfl
  have xz : d.pure sortComparator #[x, z] = .ok Term.false := by
    rw [binary_key_callback, extendedOrder]
    rfl
  have arranged : «sort/2» d sortComparator (.list [x, y, z]) = .ok (.list [y, z, x]) := by
    unfold «sort/2»
    change (d.pure sortComparator #[x, y] >>= _) = _
    rw [xy, Lynx.Except.ok_bind, «fsplit_2/6».eq_def]
    change (d.pure sortComparator #[y, z] >>= _) = _
    rw [yz, Lynx.Except.ok_bind, xz, Lynx.Except.ok_bind]
    change «fsplit_2/6» d y z sortComparator .nil (.cons x .nil) .nil = _
    rw [«fsplit_2/6».eq_def]
    change «fmergel/4» d (.list [.list [y, z, x]]) .nil sortComparator (.atom "desc") = _
    rw [«fmergel/4».eq_def]
    rfl
  unfold Lynx.apply «sort_by_orders_binary_keys_and_preserves_ties:ensures/3»
  change («order_by/3» d (.atom "sort") (.list [first, second, third])
    (.tuple #[.atom "array", .list [binaryKey extended, binaryKey accent, binaryKey accent]]) >>= _) = _
  rw [order_by_zips, «sort_entries/2»]
  change Lynx.Except.tryWith («sort/2» d sortComparator (.list [x, y, z]) >>= _) _ _ >>= _ = _
  rw [arranged, Lynx.Except.ok_bind]
  simp [«collect/2», «sorted_values/1», x, y, z, keyValue, «=:=/2»]

end Elixir.BeamJQ.IEEEPathOrderLawsTest
