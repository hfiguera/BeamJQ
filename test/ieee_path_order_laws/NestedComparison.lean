module

public import Elixir.BeamJQ.IEEEPathOrderLawsTest
public import IntegerPathOrder

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Comparison
open Elixir.BeamJQ.ObjectDeletionLawsTest (orderTerm number_order)
open Erlang.erlang

inductive ArrayScalar where
  | null
  | no
  | yes
  | integer (value : Int)
  | binary (bytes : ByteArray)
  | array (tagged : Bool) (items : List ArrayScalar)

def binaryTerm (bytes : ByteArray) : Term :=
  .bitstring bytes 0 (Term.Bitstring.valid_aligned bytes)

mutual
  def ArrayScalar.encode : ArrayScalar → Term
    | .null => .atom "nil"
    | .no => Term.false
    | .yes => Term.true
    | .integer value => .integer value
    | .binary bytes => binaryTerm bytes
    | .array tagged items =>
      if tagged then .tuple #[.atom "array", encodeArrayScalars items] else encodeArrayScalars items

  def encodeArrayScalars : List ArrayScalar → Term
    | [] => .nil
    | item :: rest => .cons item.encode (encodeArrayScalars rest)
end

def ArrayScalar.rank : ArrayScalar → Int
  | .null => 0
  | .no => 1
  | .yes => 2
  | .integer _ => 3
  | .binary _ => 4
  | .array _ _ => 5

def scalarBinaryOrder (left right : ByteArray) : Ordering :=
  Term.compare ((binaryTerm left).fuel (binaryTerm right)) (binaryTerm left) (binaryTerm right)

def comparisonTerm : Option Ordering → Term
  | none => .atom "too_deep"
  | some result => orderTerm result

mutual
  def referenceCompare (left right : ArrayScalar) (depth : Nat) : Option Ordering :=
    if depth > 10000 then none
    else
      match left, right with
      | .integer a, .integer b => some (compare a b)
      | .binary a, .binary b => some (scalarBinaryOrder a b)
      | .array _ a, .array _ b => referenceArray a b (depth + 1)
      | a, b => some (compare a.rank b.rank)

  def referenceArray (left right : List ArrayScalar) (depth : Nat) : Option Ordering :=
    match left, right with
    | [], [] => some .eq
    | [], _ :: _ => some .lt
    | _ :: _, [] => some .gt
    | a :: tailA, b :: tailB =>
      match referenceCompare a b depth with
      | some .eq => referenceArray tailA tailB depth
      | result => result
end

@[simp] theorem scalar_rank (value : ArrayScalar) :
    «rank/1» value.encode = .ok (.integer value.rank) := by
  cases value <;> try rfl
  case array tagged items => cases tagged <;> cases items <;> rfl

private theorem items_encode (tagged : Bool) (items : List ArrayScalar) :
    «items/1» (ArrayScalar.array tagged items).encode = .ok (encodeArrayScalars items) := by
  cases tagged <;> cases items <;> rfl

private theorem ranks_order (a b : Int) :
    «order/2» (.integer a) (.integer b) = .ok (orderTerm (compare a b)) := by
  unfold «order/2»
  by_cases equal : a = b
  · subst b
    simp [«=:=/2», orderTerm]
  · by_cases lower : a < b
    · simp [«=:=/2», «</2_integers», Ne.symm equal, lower, Term.true, Term.false,
        orderTerm, Int.compare_eq_lt.mpr lower]
    · have greater : b < a := by omega
      simp [«=:=/2», «</2_integers», Ne.symm equal, lower, Term.false,
        orderTerm, Int.compare_eq_gt.mpr greater]

private theorem binary_orders (a b : ByteArray) :
    «order/2» (binaryTerm a) (binaryTerm b) = .ok (orderTerm (scalarBinaryOrder a b)) := by
  unfold «order/2»
  by_cases equal : a = b
  · subst b
    have ordered : scalarBinaryOrder a a = .eq := (Term.binary_compare_eq a a).mpr rfl
    simp [«=:=/2», ordered, orderTerm]
  · have unequal : Term.compareExact ((binaryTerm b).fuel (binaryTerm a)) (binaryTerm b) (binaryTerm a) ≠ .eq :=
      fun eq => Ne.symm equal ((Term.binary_compareExact_eq b a).mp eq)
    cases ordered : scalarBinaryOrder a b with
    | eq => exact (equal ((Term.binary_compare_eq a b).mp ordered)).elim
    | lt | gt =>
      have ltCall : «</2» (binaryTerm a) (binaryTerm b) =
          .ok (if (scalarBinaryOrder a b).isLT then Term.true else Term.false) := rfl
      simp [«=:=/2», unequal, ltCall, ordered, Term.true, Term.false, orderTerm]

private theorem bounded_dispatch (left right : ArrayScalar) (depth : Nat) :
    «compare/4» left.encode right.encode (.integer depth) (.atom "ordering") =
      if depth > 10000 then .ok (.atom "too_deep")
      else if left.rank = right.rank then
        «same_type/5» (.integer left.rank) left.encode right.encode (.integer depth) (.atom "ordering")
      else .ok (orderTerm (compare left.rank right.rank)) := by
  unfold «compare/4»
  by_cases deep : depth > 10000
  · have tooDeep : (10000 : Int) < depth := Int.ofNat_lt.mpr deep
    simp [«/=/2», «>/2_integers», deep, tooDeep, Term.true]
  · have fits : ¬(10000 : Int) < depth := fun large => deep (Int.ofNat_lt.mp large)
    by_cases same : left.rank = right.rank <;>
      simp [«/=/2», «>/2_integers», «==/2_integers», deep, fits, same, ranks_order, Term.true, Term.false]

mutual
  theorem nested_comparison_matches (left right : ArrayScalar) (depth : Nat) :
      «compare/4» left.encode right.encode (.integer depth) (.atom "ordering") =
        .ok (comparisonTerm (referenceCompare left right depth)) := by
    rw [bounded_dispatch]
    unfold referenceCompare
    by_cases deep : depth > 10000
    · simp [deep, comparisonTerm]
    · simp only [deep, ite_false]
      cases left <;> cases right <;> try rfl
      all_goals try (solve | simp [ArrayScalar.rank, ArrayScalar.encode, «same_type/5», comparisonTerm, orderTerm])
      case integer.integer a b =>
        simp only [ArrayScalar.rank, ite_true, ArrayScalar.encode, comparisonTerm, «same_type/5»]
        exact number_order a b
      case binary.binary a b =>
        simp only [ArrayScalar.rank, ite_true, ArrayScalar.encode, comparisonTerm, «same_type/5»]
        exact binary_orders a b
      case array.array leftTag leftItems rightTag rightItems =>
        simp only [ArrayScalar.rank, ite_true]
        unfold «same_type/5»
        simp [«shared_container?/3», items_encode, «+/2_integers»]
        simpa only [Int.natCast_add, Int.natCast_one] using nested_array_matches leftItems rightItems (depth + 1)

  theorem nested_array_matches (left right : List ArrayScalar) (depth : Nat) :
      «compare_arrays/4» (encodeArrayScalars left) (encodeArrayScalars right) (.integer depth) (.atom "ordering") =
        .ok (comparisonTerm (referenceArray left right depth)) := by
    cases left with
    | nil => cases right <;> unfold «compare_arrays/4» <;> rfl
    | cons first rest =>
      cases right with
      | nil => unfold «compare_arrays/4»; rfl
      | cons other remaining =>
        unfold «compare_arrays/4»
        simp only [encodeArrayScalars, nested_comparison_matches first other depth, Lynx.Except.ok_bind]
        unfold referenceArray
        generalize referenceCompare first other depth = outcome
        cases outcome with
        | none => rfl
        | some order => cases order <;> first | rfl | exact nested_array_matches rest remaining depth
end

theorem nested_comparison_law (left right : Term)
    (required : «nested_comparison_reaches_first_differing_scalar:requires/2» left right = .ok Term.true) :
    «nested_comparison_reaches_first_differing_scalar:ensures/2» left right = .ok Term.true := by
  unfold «nested_comparison_reaches_first_differing_scalar:requires/2» at required
  cases left <;> cases right <;> simp [«is_integer/1», Term.true, Term.false] at required
  rename_i a b
  let sample (tagged : Bool) (value : Int) :=
    ArrayScalar.array tagged [.null, .yes, .array (!tagged) [.binary "é".toUTF8, .integer value]]
  have sameText : scalarBinaryOrder "é".toByteArray "é".toByteArray = .eq :=
    (Term.binary_compare_eq _ _).mpr rfl
  have expected : referenceCompare (sample true a) (sample false b) 0 = some (compare a b) := by
    simp [sample, referenceCompare, referenceArray, ArrayScalar.rank, sameText]
    cases compare a b <;> rfl
  have computed := nested_comparison_matches (sample true a) (sample false b) 0
  rw [expected] at computed
  simp only [Int.natCast_zero] at computed
  unfold «nested_comparison_reaches_first_differing_scalar:ensures/2» «compare_bounded/2»
  change («compare/4» (sample true a).encode (sample false b).encode (.integer 0) (.atom "ordering") >>= _) = _
  rw [computed, Lynx.Except.ok_bind]
  by_cases lower : a < b
  · simp [comparisonTerm, orderTerm, Int.compare_eq_lt.mpr lower, «</2_integers», lower, «=:=/2», Term.true]
  · by_cases greater : b < a
    · simp [comparisonTerm, orderTerm, Int.compare_eq_gt.mpr greater, «</2_integers», «>/2_integers»,
        lower, greater, «=:=/2», Term.true, Term.false]
    · have equal : a = b := by omega
      subst b
      simp [comparisonTerm, orderTerm, «</2_integers», «>/2_integers», «=:=/2», Term.true, Term.false]

end Elixir.BeamJQ.IEEEPathOrderLawsTest
