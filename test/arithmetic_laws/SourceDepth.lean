module

public import ExactDecimalDepth
public import SourceDouble
public import Lexical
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

private structure DepthStorage (value order : Term) (binary64 : Except Lynx.Exception Term) : Prop where
  zero : order = .atom "eq" →
    ∃ exponent negative cache, value = cachedDecimal [48] exponent negative cache
  positiveFinite : order = .atom "gt" → ∀ converted : Term.FiniteFloat, binary64 = .ok (.float converted) →
    ∃ digits exponent cache, digits ≠ [48] ∧ value = cachedDecimal digits exponent false cache

private theorem stored_scale_matches_depth (digits : List UInt8) (exponent : Int) (negative : Bool) :
    DepthStorage (storedAtScale digits exponent negative) (decimalDepthOrder digits negative)
      (scaleBinary64 digits exponent negative) := by
  by_cases zero : digits = [48]
  · subst digits
    constructor
    · intro _
      exact ⟨clampedZeroExponent exponent, negative, zeroCache exponent negative,
        by simp [storedAtScale]; rfl⟩
    · have order : decimalDepthOrder [48] negative = .atom "eq" := by
        simp [decimalDepthOrder, coefficientSign]
        rfl
      rw [order]
      intro impossible
      exact ((by decide : "eq" ≠ "gt") (Term.atom.inj impossible)).elim
  · have nonzero : decimalDepthOrder digits negative =
        (if negative then .atom "lt" else .atom "gt") := by
      cases negative <;> simp [decimalDepthOrder, coefficientSign, zero] <;> rfl
    constructor
    · rw [nonzero]
      cases negative
      · intro impossible
        exact ((by decide : "gt" ≠ "eq") (Term.atom.inj impossible)).elim
      · intro impossible
        exact ((by decide : "lt" ≠ "eq") (Term.atom.inj impossible)).elim
    · intro order converted binary64
      have sign : negative = false := by
        cases negative
        · rfl
        · rw [nonzero] at order
          exact ((by decide : "lt" ≠ "gt") (Term.atom.inj order)).elim
      subst negative
      have bounded : ¬ parserMaxAdjustedExponent < adjustedExponent digits exponent := by
        intro overflow
        simp [scaleBinary64, zero, overflow, signedInfinity] at binary64
      exact ⟨digits, exponent, cacheForDigits digits exponent false, zero,
        by simp [storedAtScale, zero, bounded]; rfl⟩

private theorem stored_source_matches_depth (source : DecimalSpelling) :
    DepthStorage source.result (parsedDepthOrder source.digits source.scale (negativeSign source.bytes))
      source.binary64 := by
  unfold DecimalSpelling.result DecimalSpelling.binary64 parserStorage parsedDepthOrder parserBinary64
  by_cases upper : source.digits = [48] ∨
      parserMaxAdjustedExponent < adjustedExponent source.digits source.scale
  · simpa only [upper, ↓reduceIte] using
      stored_scale_matches_depth source.digits source.scale (negativeSign source.bytes)
  · by_cases lower : source.scale < parserMinExponent
    · simpa only [upper, lower, ↓reduceIte] using
        stored_scale_matches_depth
          (digitsAtMinimum source.digits (source.digits.length + source.scale - parserMinExponent))
          parserMinExponent (negativeSign source.bytes)
    · simpa only [upper, lower, ↓reduceIte] using
        stored_scale_matches_depth source.digits source.scale (negativeSign source.bytes)

theorem accepted_source_orders_depth_and_takes_its_first_step (fuel : Nat) (source : Term)
    (binary : «is_binary/1» source = .ok Term.true)
    (accepted : «decimal_source?/1» source = .ok Term.true) :
    ∃ spelling : DecimalSpelling,
      let order := parsedDepthOrder spelling.digits spelling.scale (negativeSign spelling.bytes)
      source = decimalBinary spelling.bytes ∧
      «parse/1» source = .ok (parsedValue spelling.result) ∧
      «depth_order/1» spelling.result = .ok order ∧
      (order = .atom "eq" →
        «decrease/1» (flattenDispatch fuel) spelling.result = .ok (.atom "leaf")) ∧
      ∀ (children : List Term) (converted : Term.FiniteFloat),
        order = .atom "gt" → spelling.binary64 = .ok (.float converted) →
        «descend/3» (flattenDispatch (fuel + 1)) (Term.list children) spelling.result depthCallback =
          .ok (branchResult children (number (decreaseByOne converted))) := by
  obtain ⟨spelling, sameBytes, parsed⟩ := scanner_accepted_binary_builds_cache source binary accepted
  have ordered := (parsed_decimal_depth_compares_exactly spelling).2
  have shape := stored_source_matches_depth spelling
  refine ⟨spelling, sameBytes, parsed, ordered, ?_, ?_⟩
  · intro order
    obtain ⟨exponent, negative, cache, stored⟩ := shape.zero order
    exact (parsed_zero_depth_is_leaf fuel spelling exponent negative cache stored).2
  · intro children converted order decoded
    obtain ⟨digits, exponent, cache, nonzero, stored⟩ := shape.positiveFinite order converted decoded
    exact (parsed_positive_finite_depth_descends fuel spelling digits exponent cache children
      converted nonzero stored decoded).2

theorem parsed_underflowed_depth_law (fuel : Nat) (neg : Bool) :
    Lynx.apply «parsed_depth_orders_underflows_before_subtracting:ensures/1»
      Erlang.program.fun_table fuel (if neg then Term.true else Term.false) = .ok Term.true := by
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
  unfold Lynx.apply «parsed_depth_orders_underflows_before_subtracting:ensures/1»
  cases neg
  · change («parse/1» (decimalBinary (tinySpelling false).bytes) >>= _) = _
    rw [tiny_source_creates_signed_zero_cache, Lynx.Except.ok_bind]
    change (do
      let a ← «depth_order/1» positive
      let c ← «decrease/1» (flattenDispatch fuel) positive
      «=:=/2» (.tuple #[a, c]) _) = _
    rw [above, Lynx.Except.ok_bind, decremented, Lynx.Except.ok_bind, zero_depth_minus_one]
    exact «=:=/2_self» _
  · change («parse/1» (decimalBinary (tinySpelling true).bytes) >>= _) = _
    rw [tiny_source_creates_signed_zero_cache, Lynx.Except.ok_bind]
    change («depth_order/1» negative >>= _) = _
    rw [below]
    rfl

end Elixir.BeamJQ.ArithmeticLawsTest
