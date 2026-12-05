module

public import ParsedForest

@[expose] public section

namespace Elixir.BeamJQ.ArithmeticLawsTest

open Lynx (Term)
open Elixir.BeamJQ.DecimalInputLawsTest Elixir.BeamJQ.DecimalComparisonLawsTest
open Elixir.BeamJQ.FlattenLawsTest Elixir.BeamJQ.Evaluator.FlattenWorklist
open Elixir.BeamJQ.Decimal («parse/1»)
open Elixir.BeamJQ.Number Erlang.erlang

inductive NumericShape : Term → Prop where
  | integer (value : Int) : NumericShape (.integer value)
  | float (value : Term.FiniteFloat) : NumericShape (.float value)
  | number (value : Term) : NumericShape (number value)
  | decimal (digits exponent sign cache : Term) :
    NumericShape (decimalRepresentation digits exponent sign cache)

inductive DepthDouble where
  | finite (value : Term.FiniteFloat)
  | infinite (negative : Bool)
  | nan

def DepthDouble.encode : DepthDouble → Term
  | .finite value => .float value
  | .infinite negative => overflowValue negative
  | .nan => .atom "nan"

def DepthDouble.decremented : DepthDouble → BoundedDepth
  | .finite value => afterSubtractingOne value
  | .infinite negative => .infinite negative
  | .nan => .nan

private theorem subtracts_one_from_converted_depth (fuel : Nat) (depth : Term) (converted : DepthDouble)
    (decoded : «double/1» depth = .ok converted.encode) :
    «binary/3» (flattenDispatch fuel) (.atom "subtract") depth (.integer 1) =
      .ok (parsedValue converted.decremented.encode) := by
  have unit : «double/1» (.integer 1) = .ok (.float oneDepth) := depth_double .one
  cases converted with
  | finite value =>
    have finite := binary_finite_values fuel .subtract value oneDepth (by intro impossible; cases impossible)
    change _ = Except.ok (parsedValue (afterSubtractingOne value).encode)
    rw [show parsedValue (afterSubtractingOne value).encode = numericResult (decreaseByOne value) by
      rw [after_subtracting_one_encodes_the_decrement]; rfl]
    calc
      _ = «binary/3» (flattenDispatch fuel) (.atom "subtract") (number (.float value))
          (number (.float oneDepth)) := by
        unfold «binary/3»
        rw [decoded, Lynx.Except.ok_bind, unit, Lynx.Except.ok_bind,
          show «double/1» (number (.float value)) = .ok (.float value) from depth_double (.wrapped value),
          Lynx.Except.ok_bind,
          show «double/1» (number (.float oneDepth)) = .ok (.float oneDepth) from depth_double (.wrapped oneDepth),
          Lynx.Except.ok_bind]
        rfl
      _ = _ := finite
  | infinite negative =>
    unfold «binary/3»
    rw [decoded, Lynx.Except.ok_bind, unit, Lynx.Except.ok_bind]
    cases negative <;> rfl
  | nan =>
    unfold «binary/3»
    rw [decoded, Lynx.Except.ok_bind, unit, Lynx.Except.ok_bind]
    rfl

private theorem boxed_decrement_uses_numeric_subtraction (fuel : Nat) (depth : Term)
    (numeric : NumericShape depth) :
    Elixir.BeamJQ.Flatten.«decrement/1» (flattenDispatch fuel) depth =
      «binary/3» (flattenDispatch fuel) (.atom "subtract") depth (.integer 1) := by
  cases numeric <;> rfl

private def depthStep (children : List Term) : Option BoundedDepth → Term
  | none => .atom "leaf"
  | some next => branchResult children next.encode

private def depthReply : Option BoundedDepth → Term
  | none => .atom "leaf"
  | some next => parsedValue next.encode

private theorem opens_list_according_to_decrease (fuel : Nat) (depth : Term) (children : List Term)
    (numeric : NumericShape depth) (next : Option BoundedDepth)
    (observed : Elixir.BeamJQ.Flatten.«decrease/1» (flattenDispatch fuel) depth = .ok (depthReply next)) :
    «descend/3» (flattenDispatch (fuel + 1)) (Term.list children) depth depthCallback =
      .ok (depthStep children next) := by
  have callback : (flattenDispatch (fuel + 1)).pure depthCallback #[depth] = .ok (depthReply next) := by
    unfold flattenDispatch depthCallback
    rw [Erlang.program.«Elixir.BeamJQ.Flatten:decrease/1».pure]
    exact observed
  cases numeric <;> cases children <;> unfold «descend/3»
  all_goals
    simp only [number, decimalRepresentation, Term.list, «is_list/1», Term.true,
      Lynx.Except.guard_ok, Lynx.Except.pure_eq_ok] at callback ⊢
    rw [callback]
    cases next <;> rfl

def orderName : Ordering → String
  | .lt => "lt"
  | .eq => "eq"
  | .gt => "gt"

def numericFirstStep (order : Ordering) (converted : DepthDouble) : Option BoundedDepth :=
  if order = .eq then none else some converted.decremented

theorem numeric_forest_walk (fuel : Nat) (forest : Forest) (depth : Term) (numeric : NumericShape depth)
    (order : Ordering) (classified : Elixir.BeamJQ.Flatten.«depth_order/1» depth = .ok (.atom (orderName order)))
    (converted : DepthDouble) (decoded : order ≠ .eq → «double/1» depth = .ok converted.encode) :
    FlattenItems (flattenDispatch (fuel + 1)) depthCallback depth forest.encode
      (rootLeaves forest (numericFirstStep order converted)) := by
  apply walk_with_initial_step
  intro children
  apply opens_list_according_to_decrease _ _ _ numeric
  unfold Elixir.BeamJQ.Flatten.«decrease/1»
  rw [classified, Lynx.Except.ok_bind]
  cases order
  · have subtracts := subtracts_one_from_converted_depth fuel depth converted (decoded (by decide))
    change Elixir.BeamJQ.Flatten.«decrement/1» (flattenDispatch fuel) depth = _
    exact (boxed_decrement_uses_numeric_subtraction _ _ numeric).trans subtracts
  · rfl
  · have subtracts := subtracts_one_from_converted_depth fuel depth converted (decoded (by decide))
    change Elixir.BeamJQ.Flatten.«decrement/1» (flattenDispatch fuel) depth = _
    exact (boxed_decrement_uses_numeric_subtraction _ _ numeric).trans subtracts

theorem production_numeric_forest (fuel : Nat) (forest : Forest) (depth : Term) (numeric : NumericShape depth)
    (order : Ordering) (classified : Elixir.BeamJQ.Flatten.«depth_order/1» depth = .ok (.atom (orderName order)))
    (converted : DepthDouble) (decoded : order ≠ .eq → «double/1» depth = .ok converted.encode) :
    Elixir.BeamJQ.Flatten.«run/2» (flattenDispatch (fuel + 1)) (Term.list forest.encode) depth =
      .ok (flattenResult (rootLeaves forest (numericFirstStep order converted))) :=
  production_flatten_visits_leaves _ _ _ _
    (numeric_forest_walk fuel forest depth numeric order classified converted decoded)

private theorem integer_depth_order (value : Int) :
    Elixir.BeamJQ.Flatten.«depth_order/1» (.integer value) = .ok (.atom (orderName (compare value 0))) := by
  change «order/2» (.integer value) (.integer 0) = _
  unfold «order/2»
  by_cases negative : value < 0
  · simp [«</2_integers», «==/2», negative, Int.compare_eq_ite_lt, orderName, Term.true, Term.false]
  · by_cases zero : value = 0
    · subst value
      rfl
    · have positive : 0 < value := by omega
      simp [«</2_integers», «==/2», negative, positive, Int.compare_eq_ite_lt, orderName, Term.false]

theorem integer_forest_walk (fuel : Nat) (forest : Forest) (value : Int) (converted : DepthDouble)
    (decoded : value ≠ 0 → integerBinary64 value = .ok converted.encode) :
    FlattenItems (flattenDispatch (fuel + 1)) depthCallback (.integer value) forest.encode
      (rootLeaves forest (numericFirstStep (compare value 0) converted)) := by
  apply numeric_forest_walk _ _ _ (.integer value) (compare value 0) (integer_depth_order value)
  intro nonzero
  rw [integer_double]
  exact decoded (by intro same; subst value; exact nonzero rfl)

def floatDepthOrder (value : Term.FiniteFloat) : Ordering :=
  if value.toRat < 0 then .lt else if value.toRat = 0 then .eq else .gt

private theorem wrapped_finite_depth_order (value : Term.FiniteFloat) :
    Elixir.BeamJQ.Flatten.«depth_order/1» (number (.float value)) =
      .ok (.atom (orderName (floatDepthOrder value))) := by
  rw [flatten_wrapped_order]
  unfold floatDepthOrder
  split <;> try rfl
  split <;> rfl

theorem wrapped_integer_forest_walk (fuel : Nat) (forest : Forest) (value : Int)
    (converted : Term.FiniteFloat) (decoded : Term.FiniteFloat.ofInt value = some converted) :
    FlattenItems (flattenDispatch (fuel + 1)) depthCallback (number (.integer value)) forest.encode
      (rootLeaves forest (numericFirstStep (floatDepthOrder converted) (.finite converted))) := by
  have read : «double/1» (number (.integer value)) = .ok (.float converted) := by
    rw [«double/1».eq_def]
    change «float/1» (.integer value) = _
    simp [«float/1», decoded]
  have ordered : Elixir.BeamJQ.Flatten.«depth_order/1» (number (.integer value)) =
      Elixir.BeamJQ.Flatten.«depth_order/1» (number (.float converted)) := by
    change «compare/2» (number (.integer value)) (.integer 0) =
      «compare/2» (number (.float converted)) (.integer 0)
    unfold «compare/2»
    change («double/1» (number (.integer value)) >>= fun current =>
      «double/1» (.integer 0) >>= «order/2» current) =
      («double/1» (number (.float converted)) >>= fun current =>
        «double/1» (.integer 0) >>= «order/2» current)
    rw [read, show «double/1» (number (.float converted)) = .ok (.float converted) from
      depth_double (.wrapped converted)]
  rw [wrapped_finite_depth_order] at ordered
  exact numeric_forest_walk _ _ _ (.number _) _ ordered (.finite converted) (fun _ => read)

theorem bare_float_forest_walk (fuel : Nat) (forest : Forest) (value : Term.FiniteFloat) :
    FlattenItems (flattenDispatch (fuel + 1)) depthCallback (.float value) forest.encode
      (rootLeaves forest (numericFirstStep (floatDepthOrder value) (.finite value))) := by
  have ordered : Elixir.BeamJQ.Flatten.«depth_order/1» (.float value) =
      .ok (.atom (orderName (floatDepthOrder value))) := by
    exact wrapped_finite_depth_order value
  have read : «double/1» (.float value) = .ok (.float value) := by
    rw [«double/1».eq_def]; rfl
  exact numeric_forest_walk _ _ _ (.float _) _ ordered (.finite value) (fun _ => read)

theorem parsed_numeric_forest_walk (fuel : Nat) (forest : Forest) (source : Term)
    (binary : «is_binary/1» source = .ok Term.true)
    (accepted : Elixir.BeamJQ.Decimal.«decimal_source?/1» source = .ok Term.true) :
    ∃ spelling : DecimalSpelling, «parse/1» source = .ok (parsedValue spelling.result) ∧
      ∀ (order : Ordering) (converted : DepthDouble),
        parsedDepthOrder spelling.digits spelling.scale (negativeSign spelling.bytes) = .atom (orderName order) →
        (order ≠ .eq → spelling.binary64 = .ok converted.encode) →
        FlattenItems (flattenDispatch (fuel + 1)) depthCallback spelling.result forest.encode
          (rootLeaves forest (numericFirstStep order converted)) := by
  obtain ⟨spelling, _, parsed⟩ := scanner_accepted_binary_builds_cache source binary accepted
  refine ⟨spelling, parsed, ?_⟩
  intro order converted modeledOrder decoded
  have observed := (parsed_decimal_depth_compares_exactly spelling).2
  rw [modeledOrder] at observed
  have numeric : NumericShape spelling.result := by
    obtain ⟨digits, exponent, sign, cache, stored⟩ := spelling.result_has_decimal_shape
    rw [stored]
    exact .decimal digits exponent sign cache
  exact numeric_forest_walk fuel forest spelling.result numeric order observed converted
    (fun positive => spelling.double_eq_model.trans (decoded positive))

end Elixir.BeamJQ.ArithmeticLawsTest
