module

public import FiniteOperations
public import Traversal
import all Lynx.Term.FiniteFloat

@[expose] public section

namespace Elixir.BeamJQ.ArithmeticLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.FlattenLawsTest
open Elixir.BeamJQ.Evaluator.FlattenWorklist
open Elixir.BeamJQ.Number
open Erlang.erlang

set_option maxHeartbeats 150000
set_option maxRecDepth 1000

def zeroDepth : Term.FiniteFloat := ⟨false, 0, 0⟩
def oneDepth : Term.FiniteFloat := ⟨false, 1023, 0⟩

inductive NumericDepth where
  | zero
  | one
  | wrapped (value : Term.FiniteFloat)

def NumericDepth.float : NumericDepth → Term.FiniteFloat
  | .zero => zeroDepth
  | .one => oneDepth
  | .wrapped value => value

def NumericDepth.encode : NumericDepth → Term
  | .zero => .integer 0
  | .one => .integer 1
  | .wrapped value => number (.float value)

def flattenDispatch (depth : Nat) : Dispatcher := Dispatcher.ofTable Erlang.program.fun_table depth
def depthCallback : Term := .function false "Elixir.BeamJQ.Flatten" "decrease" 1 #[]

private def largest : Term.FiniteFloat := ⟨false, 2046, 4503599627370495⟩
private def smallest : Term.FiniteFloat := ⟨true, 2046, 4503599627370495⟩

private theorem integer_float_order (value : Int) (other : Term.FiniteFloat) :
    Term.compare ((Term.integer value).fuel (.float other)) (.integer value) (.float other) =
      compareOfLessAndEq (value : Rat) other.toRat := by
  rw [Term.compare_step]
  rfl

private theorem convert_small_integer (value : Int) (converted : Term.FiniteFloat)
    (nonnegative : 0 ≤ value) (atMostOne : value ≤ 1)
    (encoding : Term.FiniteFloat.ofInt value = some converted) :
    «double/1» (.integer value) = .ok (.float converted) := by
  have oneFits : (1 : Rat) < largest.toRat := by decide +kernel
  have zeroFits : smallest.toRat < (0 : Rat) := by decide +kernel
  have atMost : (value : Rat) ≤ 1 := Rat.intCast_le_intCast.mpr atMostOne
  have atLeast : (0 : Rat) ≤ value := Rat.intCast_le_intCast.mpr nonnegative
  have below : (value : Rat) < largest.toRat :=
    Rat.not_le.mp fun outside => Rat.not_le.mpr oneFits (Rat.le_trans outside atMost)
  have above : smallest.toRat < (value : Rat) :=
    Rat.not_le.mp fun outside => Rat.not_le.mpr zeroFits (Rat.le_trans atLeast outside)
  have fitsHigh : «>/2» (.integer value) (.float largest) = .ok Term.false := by
    simp [«>/2», integer_float_order, compareOfLessAndEq, below, Term.false]
  have fitsLow : «</2» (.integer value) (.float smallest) = .ok Term.false := by
    simp [«</2», integer_float_order, compareOfLessAndEq, Rat.not_lt.mpr (Rat.le_of_lt above), Rat.ne_of_gt above, Term.false]
  unfold largest at fitsHigh
  unfold smallest at fitsLow
  unfold «double/1»
  simp [fitsHigh, fitsLow, Term.isMember, «float/1», encoding, Term.false]

theorem depth_double (current : NumericDepth) :
    «double/1» current.encode = .ok (.float current.float) := by
  cases current
  case wrapped value => unfold «double/1»; rfl
  case zero => exact convert_small_integer 0 zeroDepth (by decide) (by decide) (by decide +kernel)
  case one => exact convert_small_integer 1 oneDepth (by decide) (by decide) (by decide +kernel)

def decreaseByOne (current : Term.FiniteFloat) : Term :=
  arithmeticValue (FiniteOperation.subtract.overflowNegative current oneDepth)
    (FiniteOperation.subtract.round current oneDepth)

private theorem subtract_number (depth : Nat) (current : NumericDepth) :
    «binary/3» (flattenDispatch depth) (.atom "subtract") current.encode (.integer 1) =
      .ok (numericResult (decreaseByOne current.float)) := by
  have one : «double/1» (.integer 1) = .ok (.float oneDepth) := depth_double .one
  have numberOne : «double/1» (number (.float oneDepth)) = .ok (.float oneDepth) :=
    depth_double (.wrapped oneDepth)
  have numberCurrent : «double/1» (number (.float current.float)) = .ok (.float current.float) :=
    depth_double (.wrapped current.float)
  calc
    _ = «binary/3» (flattenDispatch depth) (.atom "subtract")
          (number (.float current.float)) (number (.float oneDepth)) := by
      unfold «binary/3»
      simp only [depth_double current, one, numberOne, numberCurrent, Lynx.Except.ok_bind]
    _ = _ := binary_finite_values depth .subtract current.float oneDepth (by intro impossible; cases impossible)
theorem subtract_depth (depth : Nat) (current : NumericDepth) :
    Elixir.BeamJQ.Operators.«binary/3» (flattenDispatch depth) (.atom "subtract") current.encode (.integer 1) =
      .ok (numericResult (decreaseByOne current.float)) := by
  have arithmetic := subtract_number depth current
  unfold Elixir.BeamJQ.Operators.«binary/3»
  cases current <;> simp only [NumericDepth.encode, number] at arithmetic ⊢
  all_goals
    first
    | change («binary/3» (flattenDispatch depth) (.atom "subtract") (.integer 0) (.integer 1) >>= _) = _
    | change («binary/3» (flattenDispatch depth) (.atom "subtract") (.integer 1) (.integer 1) >>= _) = _
    | rename_i value
      change («binary/3» (flattenDispatch depth) (.atom "subtract") (.tuple #[.atom "number", .float value])
        (.integer 1) >>= _) = _
    rw [arithmetic, Lynx.Except.ok_bind]
    rfl

theorem compare_depth_to_zero (current : NumericDepth) :
    Elixir.BeamJQ.Comparison.«compare/2» current.encode (.integer 0) =
      «compare/2» current.encode (.integer 0) := by
  have rank : Elixir.BeamJQ.Comparison.«rank/1» current.encode = .ok (.integer 3) := by
    cases current <;> rfl
  have zeroRank : Elixir.BeamJQ.Comparison.«rank/1» (.integer 0) = .ok (.integer 3) := rfl
  unfold Elixir.BeamJQ.Comparison.«compare/2»
  rw [Elixir.BeamJQ.Comparison.«compare/4»]
  simp [rank, zeroRank, «/=/2», Elixir.BeamJQ.Comparison.«same_type/5», Term.true, Term.false]

theorem compare_wrapped_to_zero (value : Term.FiniteFloat) :
    Elixir.BeamJQ.Comparison.«compare/2» (number (.float value)) (.integer 0) =
      .ok (.atom (if value.toRat < 0 then "lt" else if value.toRat = 0 then "eq" else "gt")) := by
  rw [show number (.float value) = (NumericDepth.wrapped value).encode from rfl, compare_depth_to_zero]
  unfold «compare/2»
  change («double/1» (number (.float value)) >>= fun left =>
    «double/1» (.integer 0) >>= fun right => «order/2» left right) = _
  rw [show «double/1» (number (.float value)) = .ok (.float value) from depth_double (.wrapped value),
    Lynx.Except.ok_bind, show «double/1» (.integer 0) = .ok (.float zeroDepth) from depth_double .zero,
    Lynx.Except.ok_bind]
  unfold «order/2»
  by_cases less : value.toRat < 0 <;> by_cases equal : value.toRat = 0 <;>
    simp [«==/2», «</2», Term.compare_floats, zeroDepth, compareOfLessAndEq, less, equal, Term.true, Term.false]

private theorem decrement_depth (depth : Nat) (current : NumericDepth) :
    Elixir.BeamJQ.Flatten.«decrement/1» (flattenDispatch depth) current.encode =
      .ok (numericResult (decreaseByOne current.float)) := by
  have arithmetic := subtract_number depth current
  cases current <;> exact arithmetic

private theorem depth_order_uses_number_compare (current : NumericDepth) :
    Elixir.BeamJQ.Flatten.«depth_order/1» current.encode =
      «compare/2» current.encode (.integer 0) := by
  cases current <;> rfl

private theorem flatten_wrapped_order (value : Term.FiniteFloat) :
    Elixir.BeamJQ.Flatten.«depth_order/1» (number (.float value)) =
      .ok (.atom (if value.toRat < 0 then "lt" else if value.toRat = 0 then "eq" else "gt")) := by
  rw [show number (.float value) = (NumericDepth.wrapped value).encode from rfl,
    depth_order_uses_number_compare, ← compare_depth_to_zero]
  exact compare_wrapped_to_zero value

private theorem decrease_depth (depth : Nat) (current : NumericDepth) :
    Elixir.BeamJQ.Flatten.«decrease/1» (flattenDispatch depth) current.encode =
      .ok (if current.float.toRat = 0 then .atom "leaf" else numericResult (decreaseByOne current.float)) := by
  unfold Elixir.BeamJQ.Flatten.«decrease/1»
  cases current with
  | zero =>
    rw [depth_order_uses_number_compare]
    unfold «compare/2» «order/2»
    rfl
  | one =>
    rw [depth_order_uses_number_compare]
    have result : «compare/2» (.integer 1) (.integer 0) = .ok (.atom "gt") := by
      unfold «compare/2» «order/2»
      rfl
    change («compare/2» (.integer 1) (.integer 0) >>= _) = _
    rw [result, Lynx.Except.ok_bind]
    have nonzero : oneDepth.toRat ≠ 0 := by decide +kernel
    simpa [«==/2», NumericDepth.float, nonzero] using decrement_depth depth .one
  | wrapped value =>
    rw [show (NumericDepth.wrapped value).encode = number (.float value) from rfl,
      flatten_wrapped_order value, Lynx.Except.ok_bind]
    by_cases less : value.toRat < 0 <;> by_cases equal : value.toRat = 0 <;>
      simp [«==/2», less, equal, NumericDepth.float, Term.true, Term.false] <;>
        exact decrement_depth depth (.wrapped value)

theorem bounded_depth_callback (depth : Nat) (current : NumericDepth) :
    (flattenDispatch (depth + 1)).pure depthCallback #[current.encode] =
      .ok (if current.float.toRat = 0 then .atom "leaf" else numericResult (decreaseByOne current.float)) := by
  unfold flattenDispatch depthCallback
  rw [Erlang.program.«Elixir.BeamJQ.Flatten:decrease/1».pure]
  exact decrease_depth depth current

theorem bounded_array_descends (depth : Nat) (current : NumericDepth) (children : List Term) :
    «descend/3» (flattenDispatch (depth + 1)) (Term.list children) current.encode depthCallback =
      .ok (if current.float.toRat = 0 then .atom "leaf" else
        branchResult children (number (decreaseByOne current.float))) := by
  have check := bounded_depth_callback depth current
  cases current <;> cases children <;> unfold «descend/3»
  all_goals
    simp only [NumericDepth.encode, number, Term.list, «is_list/1», Term.true,
      Lynx.Except.guard_ok, Lynx.Except.pure_eq_ok] at *
    rw [check]
    split <;> rfl

theorem bounded_tagged_array_descends (depth : Nat) (current : NumericDepth) (children : List Term) :
    «descend/3» (flattenDispatch (depth + 1)) (arrayTerm children) current.encode depthCallback =
      .ok (if current.float.toRat = 0 then .atom "leaf" else
        branchResult children (number (decreaseByOne current.float))) := by
  conv => lhs; unfold «descend/3»
  exact bounded_array_descends depth current children

theorem production_flatten_visits_leaves (depth : Nat) (current : Term) (items leaves : List Term)
    (walk : FlattenItems (flattenDispatch depth) depthCallback current items leaves) :
    Elixir.BeamJQ.Flatten.«run/2» (flattenDispatch depth) (Term.list items) current = .ok (flattenResult leaves) := by
  have observed := flatten_visits_leaves_in_order (flattenDispatch depth) depthCallback current items leaves walk
  cases items <;> unfold Elixir.BeamJQ.Flatten.«run/2» <;> exact observed

theorem production_unbounded_forest (fuel : Nat) (forest : Forest) :
    Elixir.BeamJQ.Flatten.«run/2» (flattenDispatch fuel) (Term.list forest.encode) unbounded =
      .ok (flattenResult forest.leaves) :=
  production_flatten_visits_leaves fuel unbounded forest.encode forest.leaves
    (unbounded_walk (flattenDispatch fuel) depthCallback forest)

theorem production_unbounded_forest_law (fuel : Nat) (number : Term) :
    Lynx.apply «production_flatten_visits_unbounded_array_forests:ensures/1»
      Erlang.program.fun_table fuel number = .ok Term.true := by
  let forest : Forest := .array false .empty
    (.array false (.array false (.leaf (.number number) .empty) .empty) .empty)
  have result := production_unbounded_forest fuel forest
  unfold Lynx.apply «production_flatten_visits_unbounded_array_forests:ensures/1»
  change (Elixir.BeamJQ.Flatten.«run/2» (flattenDispatch fuel) (arrayTerm forest.encode) unbounded >>= _) = _
  have tagged : Elixir.BeamJQ.Flatten.«run/2» (flattenDispatch fuel) (arrayTerm forest.encode) unbounded =
      .ok (flattenResult forest.leaves) := by
    conv => lhs; unfold Elixir.BeamJQ.Flatten.«run/2»
    exact result
  rw [tagged, Lynx.Except.ok_bind]
  simp [forest, Forest.leaves, Leaf.encode, flattenResult, arrayTerm, «=:=/2»]

private theorem special_depth_double (name : String) :
    «double/1» (number (.atom name)) = .ok (.atom name) := by
  unfold «double/1»
  rfl

private theorem special_depth_order (name : String)
    (known : name = "nan" ∨ name = "negative_infinity" ∨ name = "positive_infinity") :
    Elixir.BeamJQ.Flatten.«depth_order/1» (number (.atom name)) =
      .ok (.atom (if name = "positive_infinity" then "gt" else "lt")) := by
  change «compare/2» (number (.atom name)) (.integer 0) = _
  change («double/1» (number (.atom name)) >>= fun left =>
    «double/1» (.integer 0) >>= fun right => «order/2» left right) = _
  rw [special_depth_double, Lynx.Except.ok_bind,
    show «double/1» (.integer 0) = .ok (.float zeroDepth) from depth_double .zero,
    Lynx.Except.ok_bind]
  unfold «order/2»
  rcases known with h | h | h <;> subst name <;> rfl

theorem special_depth_order_law :
    «depth_order_places_nan_and_negative_infinity_below_zero:ensures/0» = .ok Term.true := by
  change (do
    let nan ← Elixir.BeamJQ.Flatten.«depth_order/1» (number (.atom "nan"))
    let negative ← Elixir.BeamJQ.Flatten.«depth_order/1» (number (.atom "negative_infinity"))
    let positive ← Elixir.BeamJQ.Flatten.«depth_order/1» (number (.atom "positive_infinity"))
    «=:=/2» (.tuple #[nan, negative, positive]) (.tuple #[.atom "lt", .atom "lt", .atom "gt"])) = _
  rw [show Elixir.BeamJQ.Flatten.«depth_order/1» (number (.atom "nan")) = .ok (.atom "lt") from
      special_depth_order _ (Or.inl rfl), Lynx.Except.ok_bind,
    show Elixir.BeamJQ.Flatten.«depth_order/1» (number (.atom "negative_infinity")) = .ok (.atom "lt") from
      special_depth_order _ (Or.inr (Or.inl rfl)), Lynx.Except.ok_bind,
    show Elixir.BeamJQ.Flatten.«depth_order/1» (number (.atom "positive_infinity")) = .ok (.atom "gt") from
      special_depth_order _ (Or.inr (Or.inr rfl)), Lynx.Except.ok_bind]
  rfl

def infiniteDepth : Term := number (.atom "positive_infinity")

private theorem infinite_depth_callback (fuel : Nat) :
    (flattenDispatch (fuel + 1)).pure depthCallback #[infiniteDepth] =
      .ok (numericResult (.atom "positive_infinity")) := by
  unfold flattenDispatch depthCallback
  rw [Erlang.program.«Elixir.BeamJQ.Flatten:decrease/1».pure]
  have converted : «double/1» infiniteDepth = .ok (.atom "positive_infinity") :=
    special_depth_double _
  have positive : Elixir.BeamJQ.Flatten.«depth_order/1» infiniteDepth = .ok (.atom "gt") :=
    special_depth_order _ (Or.inr (Or.inr rfl))
  unfold Elixir.BeamJQ.Flatten.«decrease/1»
  rw [positive, Lynx.Except.ok_bind]
  change «binary/3» _ (.atom "subtract") infiniteDepth (.integer 1) = _
  unfold «binary/3»
  rw [converted, Lynx.Except.ok_bind,
    show «double/1» (.integer 1) = .ok (.float oneDepth) from depth_double .one,
    Lynx.Except.ok_bind]
  unfold «calculate/3»
  rfl

private theorem infinite_opens_lists (fuel : Nat) (children : List Term) :
    «descend/3» (flattenDispatch (fuel + 1)) (Term.list children) infiniteDepth depthCallback =
      .ok (branchResult children infiniteDepth) := by
  cases children <;> unfold «descend/3» <;>
    simp only [Term.list, «is_list/1», Term.true, Lynx.Except.guard_ok, Lynx.Except.pure_eq_ok,
      infinite_depth_callback] <;> rfl

private theorem infinite_walk (fuel : Nat) (forest : Forest) :
    FlattenItems (flattenDispatch (fuel + 1)) depthCallback infiniteDepth forest.encode forest.leaves := by
  induction forest with
  | empty => exact .empty
  | leaf value later walk =>
    have observed : «descend/3» (flattenDispatch (fuel + 1)) value.encode infiniteDepth depthCallback =
        .ok (.atom "leaf") := by
      cases value <;> unfold Leaf.encode «descend/3» <;> rfl
    exact .leaf observed walk
  | array tagged children later childWalk siblingWalk =>
    cases tagged
    · exact .branch (infinite_opens_lists fuel children.encode) childWalk siblingWalk
    · have observed : «descend/3» (flattenDispatch (fuel + 1)) (arrayTerm children.encode)
          infiniteDepth depthCallback = .ok (branchResult children.encode infiniteDepth) := by
        conv => lhs; unfold «descend/3»
        exact infinite_opens_lists fuel children.encode
      exact .branch observed childWalk siblingWalk

theorem production_infinite_forest (fuel : Nat) (forest : Forest) :
    Elixir.BeamJQ.Flatten.«run/2» (flattenDispatch (fuel + 1)) (Term.list forest.encode) infiniteDepth =
      .ok (flattenResult forest.leaves) :=
  production_flatten_visits_leaves _ _ _ _ (infinite_walk fuel forest)

theorem production_infinite_forest_law (fuel : Nat) (enough : 1 ≤ fuel) (value : Term) :
    Lynx.apply «production_flatten_keeps_the_same_positive_infinite_depth:ensures/1»
      Erlang.program.fun_table fuel value = .ok Term.true := by
  obtain ⟨previous, rfl⟩ : ∃ previous, fuel = previous + 1 := ⟨fuel - 1, by omega⟩
  let forest : Forest := .array false .empty
    (.array false (.array false (.leaf (.number value) .empty) .empty) .empty)
  unfold Lynx.apply «production_flatten_keeps_the_same_positive_infinite_depth:ensures/1»
  change (Elixir.BeamJQ.Flatten.«run/2» (flattenDispatch (previous + 1)) (arrayTerm forest.encode)
    infiniteDepth >>= _) = _
  have tagged : Elixir.BeamJQ.Flatten.«run/2» (flattenDispatch (previous + 1)) (arrayTerm forest.encode)
      infiniteDepth = .ok (flattenResult forest.leaves) := by
    conv => lhs; unfold Elixir.BeamJQ.Flatten.«run/2»
    exact production_infinite_forest previous forest
  rw [tagged, Lynx.Except.ok_bind]
  simp [forest, Forest.leaves, Leaf.encode, flattenResult, arrayTerm, «=:=/2»]

theorem bounded_flatten_law (depth : Nat) (enough : 1 ≤ depth) (value sibling : Term) :
    Lynx.apply «flatten_applies_zero_and_one_depth:ensures/2» Erlang.program.fun_table depth value sibling =
      .ok Term.true := by
  obtain ⟨previous, rfl⟩ : ∃ previous, depth = previous + 1 := ⟨depth - 1, by omega⟩
  let dispatch := flattenDispatch (previous + 1)
  let inner := Term.list [value]
  let other := Term.list [sibling]
  let items := [Term.list [inner], Term.list [other]]
  let signedZero : NumericDepth := .wrapped ⟨true, 0, 0⟩
  have leavesAtZero (current : NumericDepth) (zero : current.float.toRat = 0) (children : List Term) :
      «descend/3» dispatch (Term.list children) current.encode depthCallback = .ok (.atom "leaf") := by
    simpa only [zero, ite_true] using bounded_array_descends previous current children
  have zeroWalk (current : NumericDepth) (zero : current.float.toRat = 0) :
      FlattenItems dispatch depthCallback current.encode items items :=
    .leaf (leavesAtZero current zero [inner]) (.leaf (leavesAtZero current zero [other]) .empty)
  have decrement : decreaseByOne oneDepth = .float zeroDepth := by
    have rounded : oneDepth.add {oneDepth with negative := true} = some zeroDepth := by
      unfold Term.FiniteFloat.add
      rfl
    change arithmeticValue false (oneDepth.add {oneDepth with negative := true}) = _
    rw [rounded]
    rfl
  have opens (child : Term) :
      «descend/3» dispatch (Term.list [child]) NumericDepth.one.encode depthCallback =
        .ok (branchResult [child] (NumericDepth.wrapped zeroDepth).encode) := by
    have positive : oneDepth.toRat ≠ 0 := by decide +kernel
    simpa only [NumericDepth.float, positive, ite_false, decrement, NumericDepth.encode] using
      bounded_array_descends previous .one [child]
  have oneWalk : FlattenItems dispatch depthCallback NumericDepth.one.encode items [inner, other] :=
    .branch (opens inner) (.leaf (leavesAtZero (.wrapped zeroDepth) rfl [value]) .empty)
      (.branch (opens other) (.leaf (leavesAtZero (.wrapped zeroDepth) rfl [sibling]) .empty) .empty)
  have zero := production_flatten_visits_leaves _ _ _ _ (zeroWalk .zero rfl)
  have one := production_flatten_visits_leaves _ _ _ _ oneWalk
  have negativeZero := production_flatten_visits_leaves _ _ _ _ (zeroWalk signedZero rfl)
  unfold Lynx.apply «flatten_applies_zero_and_one_depth:ensures/2»
  change (Elixir.BeamJQ.Flatten.«run/2» dispatch (Term.list items) NumericDepth.zero.encode >>= _) = _
  rw [zero, Lynx.Except.ok_bind]
  change (Elixir.BeamJQ.Flatten.«run/2» dispatch (Term.list items) NumericDepth.one.encode >>= _) = _
  rw [one, Lynx.Except.ok_bind]
  change (Elixir.BeamJQ.Flatten.«run/2» dispatch (Term.list items) signedZero.encode >>= _) = _
  rw [negativeZero]
  simp [flattenResult, arrayTerm, items, inner, other, «=:=/2»]

end Elixir.BeamJQ.ArithmeticLawsTest
