module

public import FlattenDepth
public import DecimalDouble
public import DecimalOrdering
public import SourceCache
import all Lynx.Modules.Erlang.binary
import all Lynx.Term.FiniteFloat

@[expose] public section

namespace Elixir.BeamJQ.ArithmeticLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.DecimalComparisonLawsTest
open Elixir.BeamJQ.DecimalInputLawsTest (decimalInfinity)
open Elixir.BeamJQ.Flatten Elixir.BeamJQ.Number Erlang.erlang Erlang.binary
open Elixir.BeamJQ.Evaluator.FlattenWorklist
open Elixir.BeamJQ.FlattenLawsTest

private theorem zero_without_exponent :
    Erlang.binary.«split/2» (coefficient [48]) (Term.list [coefficient [101], coefficient [69]]) =
      .ok (Term.list [coefficient [48]]) := by
  have source : bytes? (coefficient [48]) = some [48] := bytes?_binary [48]
  have lower : bytes? (coefficient [101]) = some [101] := bytes?_binary [101]
  have upper : bytes? (coefficient [69]) = some [69] := bytes?_binary [69]
  have patterns : patterns? (Term.list [coefficient [101], coefficient [69]]) = some [[101], [69]] := by
    change patterns? (.cons (coefficient [101]) (.cons (coefficient [69]) .nil)) = _
    simp [patterns?, Term.properList?, lower, upper]
  simp only [Erlang.binary.«split/2», Erlang.binary.«split/3», source, patterns,
    Term.properList?, splitOptions?, Option.bind_some]
  simp [parts, find, longest, binary_eq, coefficient]

private theorem zero_literal (cache : Term) :
    Elixir.BeamJQ.Decimal.«new/2» (coefficient [48]) cache = .ok (cachedDecimal [48] 0 false cache) := by
  have noPoint : Erlang.binary.«split/2» (coefficient [48]) (coefficient [46]) =
      .ok (Term.list [coefficient [48]]) := Erlang.binary.split_absent 46 [48] (by decide)
  have sign : Elixir.BeamJQ.Decimal.«sign/1» (coefficient [48]) =
      .ok (.tuple #[Term.false, coefficient [48]]) := by
    cbv
  have trim : Elixir.BeamJQ.Decimal.«drop_leading_zeros/1» (coefficient [48]) =
      .ok (coefficient []) := by
    rw [Elixir.BeamJQ.Decimal.«drop_leading_zeros/1».eq_def]
    have empty : Elixir.BeamJQ.Decimal.«drop_leading_zeros/1» (coefficient []) =
        .ok (coefficient []) := by rw [Elixir.BeamJQ.Decimal.«drop_leading_zeros/1».eq_def]; rfl
    have first : matchInteger (coefficient [48]) (.integer 8) 1 false false =
        some (.integer 48, coefficient []) := matchInteger_byte 48 [] _
    rw [first]
    exact empty
  have power : Elixir.BeamJQ.Decimal.«parse_exponent/1» (coefficient [48]) = .ok (.integer 0) := by
    unfold Elixir.BeamJQ.Decimal.«parse_exponent/1»
    rw [sign, Lynx.Except.ok_bind]
    change (Elixir.BeamJQ.Decimal.«drop_leading_zeros/1» (coefficient [48]) >>= _) = _
    rw [trim, Lynx.Except.ok_bind]
    rfl
  have significant : Elixir.BeamJQ.Decimal.«coefficient/1» (coefficient [48]) =
      .ok (coefficient [48]) := by
    unfold Elixir.BeamJQ.Decimal.«coefficient/1»
    rw [trim]
    rfl
  have components : Elixir.BeamJQ.Decimal.«parts/1» (coefficient [48]) =
      .ok (.tuple #[coefficient [48], .integer 0, Term.false]) := by
    unfold Elixir.BeamJQ.Decimal.«parts/1»
    rw [sign, Lynx.Except.ok_bind]
    change (Erlang.binary.«split/2» (coefficient [48])
      (Term.list [coefficient [101], coefficient [69]]) >>= _) = _
    rw [zero_without_exponent, Lynx.Except.ok_bind]
    change (Erlang.binary.«split/2» (coefficient [48]) (coefficient [46]) >>= _) = _
    rw [noPoint, Lynx.Except.ok_bind]
    change (Elixir.BeamJQ.Decimal.«parse_exponent/1» (coefficient [48]) >>= _) = _
    rw [power, Lynx.Except.ok_bind]
    change (Elixir.BeamJQ.Decimal.«coefficient/1» (coefficient [48]) >>= _) = _
    rw [significant]
    rfl
  unfold Elixir.BeamJQ.Decimal.«new/2»
  rw [components]
  rfl

private theorem decimal_zero_key :
    Elixir.BeamJQ.Decimal.«ordering_key/1» (.integer 0) =
      Elixir.BeamJQ.Decimal.«ordering_key/1» (cachedDecimal [48] 0 false (.float zeroDepth)) := by
  conv => lhs; rw [Elixir.BeamJQ.Decimal.«ordering_key/1».eq_def]
  change (do
    let bytes ← «integer_to_binary/1» (.integer 0)
    let zero ← Elixir.BeamJQ.Decimal.«new/2» bytes (.float zeroDepth)
    Elixir.BeamJQ.Decimal.«ordering_key/1» zero) = _
  have encoded : «integer_to_binary/1» (.integer 0) = .ok (coefficient [48]) := by
    have text := encode_natural 0
    rw [decimal_text_zero] at text
    exact text
  rw [encoded, Lynx.Except.ok_bind, zero_literal, Lynx.Except.ok_bind]

theorem exact_decimal_depth_order (bytes : List UInt8) (exponent : Int) (negative : Bool) (cache : Term) :
    «depth_order/1» (cachedDecimal bytes exponent negative cache) =
      .ok (orderAtom (compare (coefficientSign bytes negative) 0)) := by
  change Elixir.BeamJQ.Decimal.«compare/2» (cachedDecimal bytes exponent negative cache) (.integer 0) = _
  have converted :
      Elixir.BeamJQ.Decimal.«compare/2» (cachedDecimal bytes exponent negative cache) (.integer 0) =
        Elixir.BeamJQ.Decimal.«compare/2» (cachedDecimal bytes exponent negative cache)
          (cachedDecimal [48] 0 false (.float zeroDepth)) := by
    unfold Elixir.BeamJQ.Decimal.«compare/2»
    rw [decimal_zero_key]
  rw [converted, compare_stored_coefficients]
  by_cases zero : bytes = [48] <;> cases negative <;> simp [decimalOrder, coefficientSign, zero] <;> rfl

theorem exact_infinite_decimal_depth_order (negative : Bool) :
    «depth_order/1» (decimalInfinity negative) =
      .ok (if negative then .atom "lt" else .atom "gt") := by
  change Elixir.BeamJQ.Decimal.«compare/2» (decimalInfinity negative) (.integer 0) = _
  unfold Elixir.BeamJQ.Decimal.«compare/2»
  rw [decimal_zero_key]
  have zero : Elixir.BeamJQ.Decimal.«ordering_key/1» (cachedDecimal [48] 0 false (.float zeroDepth)) =
      .ok (.tuple #[.integer 0, .atom "nil"]) := by
    rw [Elixir.BeamJQ.Decimal.«ordering_key/1».eq_def]
    rfl
  have infinite : Elixir.BeamJQ.Decimal.«ordering_key/1» (decimalInfinity negative) =
      .ok (.tuple #[.integer (if negative then -1 else 1), .tuple #[.integer 1000000001, coefficient []]]) := by
    rw [Elixir.BeamJQ.Decimal.«ordering_key/1».eq_def]
    cases negative <;> cbv
  rw [zero, infinite, Lynx.Except.ok_bind]
  cases negative <;> rfl

theorem exact_decimal_zero_is_leaf (fuel : Nat) (exponent : Int) (negative : Bool) (cache : Term) :
    «decrease/1» (flattenDispatch fuel) (cachedDecimal [48] exponent negative cache) = .ok (.atom "leaf") := by
  unfold «decrease/1»
  rw [exact_decimal_depth_order]
  rfl

private theorem nonzero_decimal_decrease (fuel : Nat) (bytes : List UInt8)
    (exponent : Int) (negative : Bool) (cache : Term) (nonzero : bytes ≠ [48]) :
    «decrease/1» (flattenDispatch fuel) (cachedDecimal bytes exponent negative cache) =
      «binary/3» (flattenDispatch fuel) (.atom "subtract")
        (cachedDecimal bytes exponent negative cache) (.integer 1) := by
  let raw := cachedDecimal bytes exponent negative cache
  have decrement : «decrement/1» (flattenDispatch fuel) raw =
      «binary/3» (flattenDispatch fuel) (.atom "subtract") raw (.integer 1) := rfl
  unfold «decrease/1»
  rw [exact_decimal_depth_order, Lynx.Except.ok_bind]
  have classified : orderAtom (compare (coefficientSign bytes negative) 0) =
      (if negative then .atom "lt" else .atom "gt") := by
    simp only [coefficientSign, nonzero, ite_false]
    cases negative <;> rfl
  rw [classified]
  cases negative <;> exact decrement

theorem decimal_decrement_uses_rounded_binary64 (fuel : Nat) (bytes : List UInt8)
    (exponent : Int) (negative : Bool) (cache : Term) (converted : Term.FiniteFloat)
    (nonzero : bytes ≠ [48])
    (decode : «double/1» (cachedDecimal bytes exponent negative cache) = .ok (.float converted)) :
    «decrease/1» (flattenDispatch fuel) (cachedDecimal bytes exponent negative cache) =
      .ok (numericResult (decreaseByOne converted)) := by
  let raw := cachedDecimal bytes exponent negative cache
  have subtract : «binary/3» (flattenDispatch fuel) (.atom "subtract") raw (.integer 1) =
      .ok (numericResult (decreaseByOne converted)) := by
    have sign : «double/1» (number (.float converted)) = .ok (.float converted) :=
      depth_double (.wrapped converted)
    have unit : «double/1» (.integer 1) = .ok (.float oneDepth) := depth_double .one
    have wrappedUnit : «double/1» (number (.float oneDepth)) = .ok (.float oneDepth) :=
      depth_double (.wrapped oneDepth)
    calc
      _ = «binary/3» (flattenDispatch fuel) (.atom "subtract")
        (number (.float converted)) (number (.float oneDepth)) := by
        unfold «binary/3»
        rw [show «double/1» raw = .ok (.float converted) from decode]
        simp only [sign, unit, wrappedUnit, Lynx.Except.ok_bind]
      _ = _ := binary_finite_values fuel .subtract converted oneDepth (by intro impossible; cases impossible)
  exact (nonzero_decimal_decrease _ _ _ _ _ nonzero).trans subtract

private theorem long_decimal_nonzero (depth : LongDecimal) :
    (depth.kept ++ depth.next :: depth.remaining) ≠ [48] := by
  intro zero
  have length := congrArg List.length zero
  simp [depth.precision] at length
  omega

theorem long_decimal_decrement_uses_shared_rounding (fuel : Nat) (depth : LongDecimal)
    (converted : Term.FiniteFloat) (decode : depth.binary64 = .ok (.float converted)) :
    «decrease/1» (flattenDispatch fuel) depth.encode = .ok (numericResult (decreaseByOne converted)) :=
  decimal_decrement_uses_rounded_binary64 _ _ _ _ _ _ (long_decimal_nonzero depth)
    (depth.double_eq_model.trans decode)

theorem finite_decimal_depth_descends_into_the_first_array (fuel : Nat) (digits : List UInt8)
    (exponent : Int) (negative : Bool) (cache : Term) (children : List Term)
    (converted : Term.FiniteFloat) (nonzero : digits ≠ [48])
    (decoded : «double/1» (cachedDecimal digits exponent negative cache) = .ok (.float converted)) :
    «descend/3» (flattenDispatch (fuel + 1)) (Term.list children)
      (cachedDecimal digits exponent negative cache) depthCallback =
      .ok (branchResult children (number (decreaseByOne converted))) := by
  have callback : (flattenDispatch (fuel + 1)).pure depthCallback
      #[cachedDecimal digits exponent negative cache] = .ok (numericResult (decreaseByOne converted)) := by
    unfold flattenDispatch depthCallback
    rw [Erlang.program.«Elixir.BeamJQ.Flatten:decrease/1».pure]
    exact decimal_decrement_uses_rounded_binary64 _ _ _ _ _ _ nonzero decoded
  cases children <;> unfold «descend/3»
  all_goals
    simp only [Term.list, «is_list/1», Term.true, Lynx.Except.guard_ok,
      Lynx.Except.pure_eq_ok, callback]
    rfl

theorem long_decimal_depth_descends_into_the_first_array (fuel : Nat) (depth : LongDecimal)
    (children : List Term) (converted : Term.FiniteFloat) (decoded : depth.binary64 = .ok (.float converted)) :
    «descend/3» (flattenDispatch (fuel + 1)) (Term.list children) depth.encode depthCallback =
      .ok (branchResult children (number (decreaseByOne converted))) :=
  finite_decimal_depth_descends_into_the_first_array _ _ _ _ _ _ _ (long_decimal_nonzero depth)
    (depth.double_eq_model.trans decoded)

def infinity (negative : Bool) : Term :=
  .atom (if negative then "negative_infinity" else "positive_infinity")

theorem long_decimal_decrement_keeps_infinity (fuel : Nat) (depth : LongDecimal) (negative : Bool)
    (decode : depth.binary64 = .ok (infinity negative)) :
    «decrease/1» (flattenDispatch fuel) depth.encode = .ok (numericResult (infinity negative)) := by
  have subtract := nonzero_decimal_decrease fuel _ depth.exponent depth.negative depth.cache
    (long_decimal_nonzero depth)
  change «decrease/1» (flattenDispatch fuel) depth.encode =
    «binary/3» (flattenDispatch fuel) (.atom "subtract") depth.encode (.integer 1) at subtract
  rw [subtract]
  unfold «binary/3»
  rw [depth.double_eq_model, decode, Lynx.Except.ok_bind,
    show «double/1» (.integer 1) = .ok (.float oneDepth) from depth_double .one, Lynx.Except.ok_bind]
  cases negative <;> rfl

private def hugeDecimal (cache : Term) : LongDecimal :=
  ⟨[49, 50, 51, 52, 53, 54, 55, 56, 57, 49, 50, 51, 52, 53, 54, 55, 56], 57, [],
    1000, false, cache, rfl, by decide⟩

theorem zero_depth_minus_one : decreaseByOne zeroDepth = .float ⟨true, 1023, 0⟩ := by
  have arithmetic : zeroDepth.add {oneDepth with negative := true} = some ⟨true, 1023, 0⟩ := by
    unfold zeroDepth oneDepth Term.FiniteFloat.add
    decide +kernel
  unfold decreaseByOne arithmeticValue FiniteOperation.round
  change (match zeroDepth.add {oneDepth with negative := true} with
    | some converted => Term.float converted
    | none => overflowValue (FiniteOperation.subtract.overflowNegative zeroDepth oneDepth)) = _
  rw [arithmetic]

theorem exact_decimal_depth_law (fuel : Nat) (cache : Term) :
    Lynx.apply «decimal_depth_compares_exactly_before_rounding_for_subtraction:ensures/1»
      Erlang.program.fun_table fuel cache = .ok Term.true := by
  let negativeZero : Term.FiniteFloat := ⟨true, 0, 0⟩
  let positive := cachedDecimal [49] (-1000) false (.float zeroDepth)
  let negative := cachedDecimal [49] (-1000) true (.float negativeZero)
  let zero := cachedDecimal [48] (-1000) true cache
  have below : «depth_order/1» negative = .ok (.atom "lt") :=
    exact_decimal_depth_order [49] (-1000) true (.float negativeZero)
  have keeps := exact_decimal_zero_is_leaf fuel (-1000) true cache
  have decode : «double/1» positive = .ok (.float zeroDepth) := by
    have reads := short_decimal_double [49] (-1000) false (.float zeroDepth) (by decide)
    rw [reads, «double/1».eq_def]
    rfl
  have decremented := decimal_decrement_uses_rounded_binary64 fuel [49] (-1000) false
    (.float zeroDepth) zeroDepth (by decide) decode
  have decodedHuge : (hugeDecimal cache).binary64 = .ok (infinity false) := by
    unfold LongDecimal.binary64
    have exponent : 309 < shiftedExponent (hugeDecimal cache).exponent (hugeDecimal cache).remaining := by
      change (309 : Int) < 1001
      decide
    rw [stored_number_overflows_at_large_exponents _ _ _ exponent]
    rfl
  have huge := long_decimal_decrement_keeps_infinity fuel (hugeDecimal cache) false decodedHuge
  unfold Lynx.apply «decimal_depth_compares_exactly_before_rounding_for_subtraction:ensures/1»
  change (do
    let order ← «depth_order/1» negative
    let zeroStep ← «decrease/1» (flattenDispatch fuel) zero
    let positiveStep ← «decrease/1» (flattenDispatch fuel) positive
    let hugeStep ← «decrease/1» (flattenDispatch fuel) (hugeDecimal cache).encode
    «=:=/2» (.tuple #[order, zeroStep, positiveStep, hugeStep]) _) = _
  rw [below, Lynx.Except.ok_bind]
  change («decrease/1» (flattenDispatch fuel) (cachedDecimal [48] (-1000) true cache) >>= _) = _
  rw [keeps, Lynx.Except.ok_bind]
  change («decrease/1» (flattenDispatch fuel) (cachedDecimal [49] (-1000) false (.float zeroDepth)) >>= _) = _
  rw [decremented, Lynx.Except.ok_bind, zero_depth_minus_one, huge, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

end Elixir.BeamJQ.ArithmeticLawsTest
