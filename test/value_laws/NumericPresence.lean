module

public import ArrayPresence
public import Lexical
public import SourceDouble
public import SourceExamples

@[expose] public section

namespace Elixir.BeamJQ.ValueLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Value Elixir.BeamJQ.Number
open Elixir.BeamJQ.DecimalInputLawsTest Elixir.BeamJQ.DecimalComparisonLawsTest
open Erlang.erlang

-- The bounds are applied before truncation, so (-1, 0) selects slot zero.
def inArray (size : Nat) : Term → Bool
  | .float f => decide (indexWithinBounds f ∧ truncatedFloat f < (size : Int))
  | .integer i => decide (-1 < i ∧ i < 2147483648 ∧ i < (size : Int))
  | _ => false

theorem converted_presence (items : List Term) (index : Term) :
    hasConvertedIndex (.list items) index = .ok (present (inArray items.length index)) := by
  cases index <;> try rfl
  case float f => exact converted_float_presence items f
  case integer i =>
    by_cases lower : -1 < i <;> by_cases upper : i < 2147483648
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
      simp [hasConvertedIndex, «is_number/1», «>/2_integers», «</2_integers», lower, upper,
        «trunc/1», has_index_iff_below_length, inArray, present, flag, Term.true, Term.false]
    all_goals
      simp [hasConvertedIndex, «is_number/1», «>/2_integers», «</2_integers», lower, upper,
        inArray, present, flag, Term.true, Term.false]

inductive NumericSelector : Term → Prop
  | integer (n : Int) : NumericSelector (.integer n)
  | float (f : Term.FiniteFloat) : NumericSelector (.float f)
  | wrapped (n : Term) : NumericSelector (number n)
  | decimal (digits exponent sign cache : Term) :
      NumericSelector (decimalRepresentation digits exponent sign cache)

def arrayInput (tagged : Bool) (items : List Term) : Term :=
  if tagged then array items else .list items

def presenceAfter (items : List Term) (converted : Except Lynx.Exception Term) :=
  converted >>= fun index => Except.ok (present (inArray items.length index))

theorem numeric_presence (items : List Term) (tagged : Bool) {key : Term}
    (numeric : NumericSelector key) :
    «has/2» (arrayInput tagged items) key = presenceAfter items («double/1» key) := by
  have lookup : «has/2» (.list items) key =
      («double/1» key >>= hasConvertedIndex (.list items)) := by
    cases numeric <;> cases items <;> unfold «has/2» Term.list <;> rfl
  have raw : «has/2» (.list items) key = presenceAfter items («double/1» key) := by
    rw [lookup]
    cases «double/1» key with
    | error e => rfl
    | ok index => exact converted_presence items index
  cases tagged
  · exact raw
  · rw [arrayInput, ite_eq_left rfl, array, «has/2»]
    exact raw

theorem integer_presence (items : List Term) (tagged : Bool) (n : Int) :
    «has/2» (arrayInput tagged items) (.integer n) = presenceAfter items (integerBinary64 n) ∧
    «has/2» (arrayInput tagged items) (number (.integer n)) =
      presenceAfter items («float/1» (.integer n)) := by
  rw [numeric_presence items tagged (.integer n), integer_double,
    numeric_presence items tagged (.wrapped (.integer n)), number, «double/1».eq_def]
  exact ⟨rfl, rfl⟩

theorem float_presence (items : List Term) (tagged : Bool) (f : Term.FiniteFloat) :
    let result := Except.ok (ε := Lynx.Exception)
      (present (decide (indexWithinBounds f ∧ truncatedFloat f < (items.length : Int))))
    «has/2» (arrayInput tagged items) (.float f) = result ∧
    «has/2» (arrayInput tagged items) (number (.float f)) = result := by
  rw [numeric_presence items tagged (.float f), numeric_presence items tagged (.wrapped (.float f))]
  unfold number «double/1»
  exact ⟨rfl, rfl⟩

theorem special_presence (items : List Term) (tagged : Bool) (name : String) :
    «has/2» (arrayInput tagged items) (number (.atom name)) = .ok (present false) := by
  rw [numeric_presence items tagged (.wrapped (.atom name)), number, «double/1».eq_def]
  rfl

theorem decimal_source_presence (items : List Term) (tagged : Bool) (bytes : List UInt8)
    (accepted : decimalSyntax bytes = true) :
    ∃ source : DecimalSpelling, source.bytes = bytes ∧
      Elixir.BeamJQ.Decimal.«parse/1» (decimalBinary bytes) = .ok (parsedValue source.result) ∧
      «has/2» (arrayInput tagged items) source.result = presenceAfter items source.binary64 := by
  obtain ⟨source, same, parsed⟩ := every_accepted_decimal_builds_its_modeled_cache bytes accepted
  refine ⟨source, same, parsed, ?_⟩
  have numeric : NumericSelector source.result := by
    obtain ⟨_, _, _, _, shape⟩ := source.result_has_decimal_shape
    rw [shape]
    exact .decimal _ _ _ _
  rw [numeric_presence items tagged numeric, source.double_eq_model]

theorem decimal_presence_law (items : Term)
    (required : «array_presence_uses_decimal_conversion:requires/1» items = .ok Term.true) :
    «array_presence_uses_decimal_conversion:ensures/1» items = .ok Term.true := by
  obtain ⟨values, rfl⟩ := finite_list_of_length_requirement items required
  unfold «array_presence_uses_decimal_conversion:ensures/1»
  change (Elixir.BeamJQ.Decimal.«parse/1» (decimalBinary halfSpelling.bytes) >>= _) = _
  rw [half_source_creates_its_cache, Lynx.Except.ok_bind]
  let half := storedDecimal [53] (-1) false (.float halfCache)
  have positive := numeric_presence values false
    (show NumericSelector half from .decimal _ _ _ _)
  have reads : «double/1» half = .ok (.float halfCache) := by cbv
  rw [reads] at positive
  have negative := (float_presence values true ⟨true, 1022, 0⟩).1
  change («has/2» (arrayInput false values) half >>= _) = _
  rw [positive, presenceAfter, Lynx.Except.ok_bind, Lynx.Except.ok_bind]
  change («has/2» (arrayInput true values) (.float ⟨true, 1022, 0⟩) >>= _) = _
  rw [negative, Lynx.Except.ok_bind]
  have bounds : indexWithinBounds halfCache ∧ indexWithinBounds ⟨true, 1022, 0⟩ := by decide +kernel
  have truncs : truncatedFloat halfCache = 0 ∧ truncatedFloat ⟨true, 1022, 0⟩ = 0 := by decide +kernel
  cases values <;>
    simp [inArray, bounds.1, bounds.2, truncs.1, truncs.2, present, flag, «=:=/2», «=/=/2», Term.list]

end Elixir.BeamJQ.ValueLawsTest
