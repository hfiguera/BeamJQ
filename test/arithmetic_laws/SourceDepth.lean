module

public import ExactDecimalDepth
public import SourceDouble
public import SourceExamples

@[expose] public section

namespace Elixir.BeamJQ.ArithmeticLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Decimal Elixir.BeamJQ.DecimalInputLawsTest
open Elixir.BeamJQ.DecimalComparisonLawsTest
open Elixir.BeamJQ.Flatten Elixir.BeamJQ.Evaluator.FlattenWorklist
open Elixir.BeamJQ.FlattenLawsTest Erlang.erlang

def decimalDepthOrder (digits : List UInt8) (negative : Bool) : Term :=
  orderAtom (compare (coefficientSign digits negative) 0)

private theorem stored_scale_depth_order (digits : List UInt8) (exponent : Int) (negative : Bool) :
    «depth_order/1» (storedAtScale digits exponent negative) = .ok (decimalDepthOrder digits negative) := by
  unfold storedAtScale decimalDepthOrder
  by_cases zero : digits = [48]
  · subst digits
    simp only [↓reduceIte]
    exact exact_decimal_depth_order _ _ _ _
  · by_cases high : parserMaxAdjustedExponent < adjustedExponent digits exponent
    · simp only [zero, high, ↓reduceIte]
      rw [exact_infinite_decimal_depth_order]
      cases negative <;> simp [coefficientSign, zero] <;> rfl
    · simp only [zero, high, ↓reduceIte]
      exact exact_decimal_depth_order _ _ _ _

def parsedDepthOrder (digits : List UInt8) (exponent : Int) (negative : Bool) : Term :=
  if digits = [48] ∨ parserMaxAdjustedExponent < adjustedExponent digits exponent then
    decimalDepthOrder digits negative
  else if exponent < parserMinExponent then
    decimalDepthOrder (digitsAtMinimum digits (digits.length + exponent - parserMinExponent)) negative
  else decimalDepthOrder digits negative

theorem parsed_decimal_depth_compares_exactly (source : DecimalSpelling) :
    «parse/1» (decimalBinary source.bytes) = .ok (parsedValue source.result) ∧
      «depth_order/1» source.result =
        .ok (parsedDepthOrder source.digits source.scale (negativeSign source.bytes)) := by
  refine ⟨parse_fills_modeled_cache source, ?_⟩
  unfold DecimalSpelling.result parserStorage parsedDepthOrder
  split
  · exact stored_scale_depth_order _ _ _
  · split <;> exact stored_scale_depth_order _ _ _

theorem parsed_zero_depth_is_leaf (fuel : Nat) (source : DecimalSpelling) (exponent : Int)
    (negative : Bool) (cache : Term) (stored : source.result = cachedDecimal [48] exponent negative cache) :
    «parse/1» (decimalBinary source.bytes) = .ok (parsedValue source.result) ∧
      «decrease/1» (flattenDispatch fuel) source.result = .ok (.atom "leaf") :=
  ⟨parse_fills_modeled_cache source, stored ▸ exact_decimal_zero_is_leaf fuel exponent negative cache⟩

theorem parsed_positive_finite_depth_descends (fuel : Nat) (source : DecimalSpelling)
    (digits : List UInt8) (exponent : Int) (cache : Term) (children : List Term)
    (converted : Term.FiniteFloat) (nonzero : digits ≠ [48])
    (stored : source.result = cachedDecimal digits exponent false cache)
    (decoded : source.binary64 = .ok (.float converted)) :
    «parse/1» (decimalBinary source.bytes) = .ok (parsedValue source.result) ∧
      «descend/3» (flattenDispatch (fuel + 1)) (Term.list children) source.result depthCallback =
        .ok (branchResult children (number (decreaseByOne converted))) := by
  refine ⟨parse_fills_modeled_cache source, ?_⟩
  have readDepth := source.double_eq_model.trans decoded
  rw [stored] at readDepth ⊢
  exact finite_decimal_depth_descends_into_the_first_array _ _ _ _ _ _ _ nonzero readDepth

theorem parsed_underflowed_depth_law (fuel : Nat) :
    Lynx.apply «parsed_depth_orders_underflows_before_subtracting:ensures/0»
      Erlang.program.fun_table fuel = .ok Term.true := by
  let positive := cachedDecimal [49] (-1000) false (.float zeroDepth)
  let negative := cachedDecimal [49] (-1000) true (.float ⟨true, 0, 0⟩)
  have above : «depth_order/1» positive = .ok (.atom "gt") :=
    exact_decimal_depth_order [49] (-1000) false (.float zeroDepth)
  have below : «depth_order/1» negative = .ok (.atom "lt") :=
    exact_decimal_depth_order [49] (-1000) true (.float ⟨true, 0, 0⟩)
  have decoded : (tinySpelling false).binary64 = .ok (.float zeroDepth) := rfl
  have reads : Elixir.BeamJQ.Number.«double/1» positive = .ok (.float zeroDepth) :=
    (tinySpelling false).double_eq_model.trans decoded
  have decremented := decimal_decrement_uses_rounded_binary64 fuel [49] (-1000) false
    (.float zeroDepth) zeroDepth (by decide) reads
  unfold Lynx.apply «parsed_depth_orders_underflows_before_subtracting:ensures/0»
  change («parse/1» (decimalBinary (tinySpelling false).bytes) >>= _) = _
  rw [tiny_source_creates_signed_zero_cache, Lynx.Except.ok_bind]
  change («parse/1» (decimalBinary (tinySpelling true).bytes) >>= _) = _
  rw [tiny_source_creates_signed_zero_cache, Lynx.Except.ok_bind]
  change (do
    let a ← «depth_order/1» positive
    let b ← «depth_order/1» negative
    let c ← «decrease/1» (flattenDispatch fuel) positive
    «=:=/2» (.tuple #[a, b, c]) _) = _
  rw [above, Lynx.Except.ok_bind, below, Lynx.Except.ok_bind, decremented, Lynx.Except.ok_bind,
    zero_depth_minus_one]
  exact «=:=/2_self» _

end Elixir.BeamJQ.ArithmeticLawsTest
