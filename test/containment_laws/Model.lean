module

public import ByteMatch
public import OrderedEntries
public import IntegerComparison
public import DecimalOrdering
public import DecimalDouble
public import Elixir.BeamJQ.ContainmentLawsTest

@[expose] public section

namespace Elixir.BeamJQ.ContainmentLawsTest

open Lynx (Term)
open Elixir.BeamJQ.DecimalComparisonLawsTest (integerBinary64)
open Elixir.BeamJQ.ObjectLawsTest (orderedObject)
open Elixir.BeamJQ.StringContainmentLawsTest (bytesTerm)

abbrev Fields := List (Term × Term)
def missing := Term.atom "missing"
def lookup (fields : Fields) (key : Term) := (Term.mapLookup fields key).getD missing

-- Raw maps use Lynx's unspecified enumeration order. Ordered objects
-- traverse the stored keys in insertion order, including on error paths.
def entries (fields : Fields) : Option (List Term) → Fields
  | none => Term.mapEntries fields
  | some keys => keys.map fun key => (key, lookup fields key)

inductive Kind where
  | null | no | yes | number | string | array | object
  deriving DecidableEq

-- Exact integer and decimal families need no conversion hypotheses.
-- The computed family also admits integers with a modeled binary64 conversion.
inductive Family where
  | integers | computed | decimals

inductive Double where
  | finite (value : Term.FiniteFloat)
  | nan | pos | neg

def Double.value : Double → Term
  | .finite f => .float f
  | .nan => .atom "nan"
  | .pos => .atom "positive_infinity"
  | .neg => .atom "negative_infinity"

def Double.equal : Double → Double → Bool
  | .finite x, .finite y => decide (x.toRat = y.toRat)
  | .pos, .pos | .neg, .neg => true
  | _, _ => false

def roundedInteger (n : Int) : Option Double :=
  match integerBinary64 n with
  | .ok (.float f) => some (.finite f)
  | .ok (.atom "negative_infinity") => some .neg
  | .ok (.atom "positive_infinity") => some .pos
  | _ => none

inductive Node where
  | null | no | yes
  | integer (value : Int)
  | computed (d : Double)
  | decimal (digits : List UInt8) (scale : Int) (negative : Bool) (cache : Term)
  | string (bytes : List UInt8)
  | array (tagged : Bool) (items : List Term)
  | object (fields : Fields) (order : Option (List Term))

def Node.kind : Node → Kind
  | .null => .null
  | .no => .no
  | .yes => .yes
  | .integer _ | .computed _ | .decimal .. => .number
  | .string _ => .string
  | .array .. => .array
  | .object .. => .object

def Node.encode : Node → Term
  | .null => .atom "nil"
  | .no => Term.false
  | .yes => Term.true
  | .integer n => .integer n
  | .computed d => .tuple #[.atom "number", d.value]
  | .decimal digits scale negative cache =>
    Elixir.BeamJQ.DecimalComparisonLawsTest.cachedDecimal digits scale negative cache
  | .string bytes => bytesTerm bytes
  | .array false xs => .list xs
  | .array true xs => .tuple #[.atom "array", .list xs]
  | .object fields none => .map fields
  | .object fields (some keys) => orderedObject (.map fields) keys.reverse

def readNode (t : Term) : Node :=
  match t with
  | .atom "nil" => .null
  | .atom "false" => .no
  | .atom "true" => .yes
  | .integer n => .integer n
  | .tuple ⟨[.atom "number", .float f]⟩ => .computed (.finite f)
  | .tuple ⟨[.atom "number", .atom "nan"]⟩ => .computed .nan
  | .tuple ⟨[.atom "number", .atom "positive_infinity"]⟩ => .computed .pos
  | .tuple ⟨[.atom "number", .atom "negative_infinity"]⟩ => .computed .neg
  | .tuple ⟨[.atom "decimal", .bitstring digits _ _, .integer scale, .atom sign, cache]⟩ =>
    .decimal digits.data.toList scale (sign == "true") cache
  | .bitstring bytes _ _ => .string bytes.data.toList
  | .map fields =>
    match Term.getMapKeys [.atom "__struct__", .atom "fields", .atom "reverse_keys"] t with
    | [.atom "Elixir.BeamJQ.Object", .map data, keys] =>
      .object data (some (keys.properList?.getD []).reverse)
    | _ => .object fields none
  | .tuple ⟨[.atom "array", xs]⟩ => .array true (xs.properList?.getD [])
  | value => .array false (value.properList?.getD [])

def Node.Valid : Node → Family → Prop
  | .integer n, family => family = .integers ∨ (family = .computed ∧ (roundedInteger n).isSome)
  | .computed _, family => family = .computed
  | .decimal .., family => family = .decimals
  | .object fields none, _ => Term.mapLookup fields (.atom "__struct__") = none
  | .object fields (some keys), _ => ∀ k ∈ keys, (Term.mapLookup fields k).isSome
  | _, _ => True

def Node.children : Node → List Term
  | .array _ items => items
  | .object fields _ => fields.map Prod.snd
  | _ => []

-- The inductive domain constrains only representation and children.
-- No matching or comparison results are assumed.
inductive Supported (family : Family) : Term → Prop
  | node (v : Node) (valid : v.Valid family) (children : ∀ x ∈ v.children, Supported family x) :
      Supported family v.encode

theorem read_encode {family : Family} (v : Node) (valid : v.Valid family) : readNode v.encode = v := by
  cases v with
  | array tagged items =>
    cases tagged
    · cases items <;> simp [Node.encode, readNode, Term.list, Term.properList?]
    · simp [Node.encode, readNode]
  | object fields order =>
    cases order with
    | none =>
      change Term.mapLookup fields (.atom "__struct__") = none at valid
      simp [Node.encode, readNode, Term.getMapKeys_map, valid]
    | some keys =>
      change Node.object fields (some ((Term.list keys.reverse).properList?.getD []).reverse) = _
      simp
  | computed d => cases d <;> rfl
  | decimal digits scale negative cache =>
    cases negative <;> simp [Node.encode, Elixir.BeamJQ.DecimalComparisonLawsTest.cachedDecimal,
      Elixir.BeamJQ.DecimalComparisonLawsTest.coefficient, readNode]
  | string bytes => simp [Node.encode, readNode, bytesTerm]
  | _ => rfl

-- None is the depth error. A scan only observes it if it reaches that child.
abbrev Outcome := Option Bool

def every (xs : List α) (p : α → Outcome) : Outcome :=
  xs.foldr (fun x rest => if p x = some true then rest else p x) (some true)

def anyMatch (xs : List α) (p : α → Outcome) : Outcome :=
  xs.foldr (fun x rest => if p x = some false then rest else p x) (some false)

def compareNode (child : Term → Term → Outcome) : Node → Node → Outcome
  | .null, .null | .no, .no | .yes, .yes => some true
  | .integer n, .integer m => some (decide (n = m))
  | .integer n, .computed b => (roundedInteger n).map (fun a => a.equal b)
  | .computed a, .integer n => (roundedInteger n).map (fun b => a.equal b)
  | .computed a, .computed b => some (a.equal b)
  | .decimal a i sa _, .decimal b j sb _ =>
    some (decide (Elixir.BeamJQ.DecimalComparisonLawsTest.decimalOrder a i sa b j sb = .eq))
  | .string s, .string p => some (decide (p <:+: s))
  | .array _ xs, .array _ ys => every ys fun y => anyMatch xs fun x => child x y
  | .object fields _, .object requested order =>
    every (entries requested order) fun e => child (lookup fields e.1) e.2
  | _, _ => some false

def absent : Term → Bool
  | .atom "missing" => true
  | _ => false

def matchesAt : Nat → Term → Term → Outcome
  | 0, _, _ => none
  | remaining + 1, x, y =>
    if absent x then some false else compareNode (matchesAt remaining) (readNode x) (readNode y)

def answer : Outcome → Term
  | none => .atom "too_deep"
  | some b => if b then Term.true else Term.false

def nested : Term := .function false "Elixir.BeamJQ.Containment" "nested_contains" 3 #[]
abbrev dispatch (fuel : Nat) := Lynx.Dispatcher.ofTable Erlang.program.fun_table fuel

end Elixir.BeamJQ.ContainmentLawsTest
