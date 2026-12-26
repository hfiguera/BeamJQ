module

public import Preparation
public import MixedOrder
public import DecimalOrdering

@[expose] public section

namespace Elixir.BeamJQ.ObjectComparisonLawsTest

open Lynx (Term)
open Elixir.BeamJQ.IEEEPathOrderLawsTest (NumericOrder)
open Elixir.BeamJQ.DecimalComparisonLawsTest (cachedDecimal decimalOrder compare_stored_coefficients)
open Elixir.BeamJQ.ObjectDeletionLawsTest (orderTerm)

structure Stored where
  digits : List UInt8
  exponent : Int
  negative : Bool
  cache : Term

def storedOrder : NumericOrder Stored where
  encode a := cachedDecimal a.digits a.exponent a.negative a.cache
  compare a b := decimalOrder a.digits a.exponent a.negative b.digits b.exponent b.negative
  rank a := by obtain ⟨_,_,s,_⟩ := a; cases s <;> rfl
  compares a b := by
    unfold Elixir.BeamJQ.Number.«compare/2»
    exact compare_stored_coefficients _ _ _ _ _ _ _ _

-- The object history affects representation only. Names come from the visible fields.
inductive Tree (α : Type) where
  | null | no | yes
  | number (n : α)
  | string (bytes : ByteArray)
  | array (tagged : Bool) (items : List (Tree α))
  | obj (history : Option (List Term)) (fields : List (ByteArray × Tree α))

abbrev Members (α : Type) := List (ByteArray × Tree α)

def Tree.rank : Tree α → Int
  | .null => 0
  | .no => 1
  | .yes => 2
  | .number _ => 3
  | .string _ => 4
  | .array .. => 5
  | .obj .. => 6

def Tree.encode (m : NumericOrder α) : Tree α → Term
  | .null => .atom "nil"
  | .no => Term.false
  | .yes => Term.true
  | .number n => m.encode n
  | .string bytes => binaryKey bytes
  | .array tag xs =>
    let items := Term.list (xs.map fun x => x.encode m)
    if tag then .tuple #[.atom "array", items] else items
  | .obj ks fs => object (fs.map fun p => (binaryKey p.1, p.2.encode m)) ks
termination_by t => sizeOf t
decreasing_by
  all_goals have h := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  · simp_all; omega
  · cases p; simp_all; omega

def fields (m : NumericOrder α) (fs : Members α) :=
  fs.map fun p => (binaryKey p.1, p.2.encode m)

theorem binary_fields (m : NumericOrder α) (fs : Members α) : BinaryFields (fields m fs) := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨q.1, rfl⟩

def field (k : ByteArray) : Members α → Tree α
  | [] => .null
  | (name, v) :: fs => if k = name then v else field k fs

theorem read_field (m : NumericOrder α) (fs : Members α) (k : ByteArray)
    (has : (Term.mapLookup (fields m fs) (binaryKey k)).isSome) :
    Erlang.erlang.«map_get/2» (binaryKey k) (.map (fields m fs)) = .ok ((field k fs).encode m) := by
  have get : Term.mapLookup (fields m fs) (binaryKey k) = some ((field k fs).encode m) := by
    induction fs with
    | nil => contradiction
    | cons p ps ih =>
      obtain ⟨name, v⟩ := p
      by_cases h : k = name
      · simp [fields, field, h, Term.mapLookup_cons]
      · have diff := mt (Term.binary_compareExact_eq k name).mp h
        simp only [fields, List.map_cons, Term.mapLookup_cons, binaryKey, diff, ↓reduceIte, field, h] at has ⊢
        exact ih has
  simp [Erlang.erlang.«map_get/2», get]

def keyBytes : Term → ByteArray
  | .bitstring b _ _ => b
  | _ => .empty

def names (m : NumericOrder α) (fs : Members α) :=
  (Term.sort (rawNames (fields m fs))).map keyBytes

theorem names_eq (m : NumericOrder α) (fs : Members α) {ks : List ByteArray}
    (prepared : Prepared (fields m fs) ks) : names m fs = ks := by
  obtain ⟨sorted, _, native, proof⟩ := prepare _ (binary_fields m fs)
  have same := same_names (binary_fields m fs) (binary_fields m fs) prepared proof (fun _ => rfl)
  rw [← same] at native
  have sort (items : List Term) :
      Elixir.Enum.«sort/1» (.list items) = .ok (.list (Term.sort items)) := by
    have single : Elixir.Enum.«sort/1» (.list items) = Erlang.lists.«sort/1» (.list items) := by
      cases items <;> rfl
    rw [single]
    simp [Erlang.lists.«sort/1»]
  rw [sort] at native
  have eq := congrArg (fun t : Term => t.properList?) (Except.ok.inj native)
  simp at eq
  simp [names, eq, Function.comp_def, keyBytes, binaryKey]

end Elixir.BeamJQ.ObjectComparisonLawsTest
