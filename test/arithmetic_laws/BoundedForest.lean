module

public import FlattenDepth

@[expose] public section

namespace Elixir.BeamJQ.ArithmeticLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.FlattenLawsTest Elixir.BeamJQ.Evaluator.FlattenWorklist
open Elixir.BeamJQ.Number Erlang.erlang

inductive BoundedDepth where
  | numeric (depth : NumericDepth)
  | infinite (negative : Bool)
  | nan

def BoundedDepth.encode : BoundedDepth → Term
  | .numeric depth => depth.encode
  | .infinite negative => number (overflowValue negative)
  | .nan => number (.atom "nan")

def afterRounded (negative : Bool) : Option Term.FiniteFloat → BoundedDepth
  | some rounded => .numeric (.wrapped rounded)
  | none => .infinite negative

def afterSubtractingOne (value : Term.FiniteFloat) : BoundedDepth :=
  afterRounded value.negative (FiniteOperation.subtract.round value oneDepth)

def BoundedDepth.next : BoundedDepth → Option BoundedDepth
  | .numeric depth => if depth.float.toRat = 0 then none else some (afterSubtractingOne depth.float)
  | .infinite negative => some (.infinite negative)
  | .nan => some .nan

private theorem after_rounded_encodes_the_decrement (negative : Bool) (rounded : Option Term.FiniteFloat) :
    (afterRounded negative rounded).encode = number (arithmeticValue negative rounded) := by
  cases rounded <;> rfl

theorem after_subtracting_one_encodes_the_decrement (value : Term.FiniteFloat) :
    (afterSubtractingOne value).encode = number (decreaseByOne value) :=
  after_rounded_encodes_the_decrement value.negative (FiniteOperation.subtract.round value oneDepth)

private theorem negative_infinite_depth_callback (fuel : Nat) :
    (flattenDispatch (fuel + 1)).pure depthCallback #[number (overflowValue true)] =
      .ok (numericResult (overflowValue true)) := by
  unfold flattenDispatch depthCallback
  rw [Erlang.program.«Elixir.BeamJQ.Flatten:decrease/1».pure]
  have converted : «double/1» (number (overflowValue true)) = .ok (overflowValue true) :=
    special_depth_double _
  have negative : Elixir.BeamJQ.Flatten.«depth_order/1» (number (overflowValue true)) =
      .ok (.atom "lt") := special_depth_order _ (Or.inr (Or.inl rfl))
  unfold Elixir.BeamJQ.Flatten.«decrease/1»
  rw [negative, Lynx.Except.ok_bind]
  change «binary/3» _ (.atom "subtract") (number (overflowValue true)) (.integer 1) = _
  unfold «binary/3»
  rw [converted, Lynx.Except.ok_bind,
    show «double/1» (.integer 1) = .ok (.float oneDepth) from depth_double .one,
    Lynx.Except.ok_bind]
  unfold «calculate/3»
  rfl

private theorem nan_depth_callback (fuel : Nat) :
    (flattenDispatch (fuel + 1)).pure depthCallback #[number (.atom "nan")] =
      .ok (numericResult (.atom "nan")) := by
  unfold flattenDispatch depthCallback
  rw [Erlang.program.«Elixir.BeamJQ.Flatten:decrease/1».pure]
  have compared : Elixir.BeamJQ.Flatten.«depth_order/1» (number (.atom "nan")) =
      .ok (.atom "lt") := special_depth_order _ (Or.inl rfl)
  unfold Elixir.BeamJQ.Flatten.«decrease/1»
  rw [compared, Lynx.Except.ok_bind]
  change «binary/3» _ (.atom "subtract") (number (.atom "nan")) (.integer 1) = _
  unfold «binary/3»
  rw [special_depth_double, Lynx.Except.ok_bind,
    show «double/1» (.integer 1) = .ok (.float oneDepth) from depth_double .one,
    Lynx.Except.ok_bind]
  rfl

private theorem bounded_state_opens_list (fuel : Nat) (current : BoundedDepth) (children : List Term) :
    «descend/3» (flattenDispatch (fuel + 1)) (Term.list children) current.encode depthCallback =
      .ok (match current.next with
        | none => .atom "leaf"
        | some depth => branchResult children depth.encode) := by
  cases current with
  | numeric depth =>
    change «descend/3» (flattenDispatch (fuel + 1)) (Term.list children) depth.encode depthCallback = _
    rw [bounded_array_descends]
    by_cases zero : depth.float.toRat = 0
    · simp only [BoundedDepth.next, zero, ↓reduceIte]
    · simp only [BoundedDepth.next, zero, ↓reduceIte, after_subtracting_one_encodes_the_decrement]
  | infinite negative =>
    cases negative
    · exact infinite_opens_lists fuel children
    · change «descend/3» (flattenDispatch (fuel + 1)) (Term.list children)
        (number (overflowValue true)) depthCallback =
        .ok (branchResult children (number (overflowValue true)))
      cases children <;> unfold «descend/3» <;>
        simp only [Term.list, «is_list/1», Term.true, Lynx.Except.guard_ok, Lynx.Except.pure_eq_ok,
          negative_infinite_depth_callback] <;> rfl
  | nan =>
    change «descend/3» (flattenDispatch (fuel + 1)) (Term.list children)
        (number (.atom "nan")) depthCallback =
        .ok (branchResult children (number (.atom "nan")))
    cases children <;> unfold «descend/3» <;>
      simp only [Term.list, «is_list/1», Term.true, Lynx.Except.guard_ok, Lynx.Except.pure_eq_ok,
        nan_depth_callback] <;> rfl

def boundedLeaves : Forest → BoundedDepth → List Term
  | .empty, _ => []
  | .leaf value later, depth => value.encode :: boundedLeaves later depth
  | .array tagged children later, depth =>
    match depth.next with
    | none => (if tagged then arrayTerm children.encode else Term.list children.encode) ::
        boundedLeaves later depth
    | some next => boundedLeaves children next ++ boundedLeaves later depth

theorem flatten_keeps_nonarray_leaf (dispatch : Dispatcher) (current decrease : Term) (leaf : Leaf) :
    «descend/3» dispatch leaf.encode current decrease = .ok (.atom "leaf") := by
  cases current <;> cases leaf <;> simp only [Leaf.encode] <;> rw [«descend/3».eq_def]
  all_goals first | rfl | split <;> simp_all [«is_list/1», Term.false]
  all_goals split <;> rfl

theorem bounded_walk (fuel : Nat) (forest : Forest) (current : BoundedDepth) :
    FlattenItems (flattenDispatch (fuel + 1)) depthCallback current.encode forest.encode
      (boundedLeaves forest current) := by
  induction forest generalizing current with
  | empty => exact .empty
  | leaf value later walk =>
    exact .leaf (flatten_keeps_nonarray_leaf _ _ _ value) (walk current)
  | array tagged children later childWalk siblingWalk =>
    let item := if tagged then arrayTerm children.encode else Term.list children.encode
    have observed : «descend/3» (flattenDispatch (fuel + 1)) item current.encode depthCallback =
        .ok (match current.next with
          | none => .atom "leaf"
          | some depth => branchResult children.encode depth.encode) := by
      cases tagged
      · exact bounded_state_opens_list fuel current children.encode
      · change «descend/3» (flattenDispatch (fuel + 1)) (arrayTerm children.encode)
          current.encode depthCallback = _
        conv => lhs; unfold «descend/3»
        exact bounded_state_opens_list fuel current children.encode
    change FlattenItems (flattenDispatch (fuel + 1)) depthCallback current.encode
      (item :: later.encode) _
    cases next : current.next with
    | none =>
      simp only [boundedLeaves, next]
      rw [next] at observed
      exact .leaf observed (siblingWalk current)
    | some nextDepth =>
      simp only [boundedLeaves, next]
      rw [next] at observed
      exact .branch observed (childWalk nextDepth) (siblingWalk current)

theorem production_bounded_forest (fuel : Nat) (forest : Forest) (depth : BoundedDepth) :
    Elixir.BeamJQ.Flatten.«run/2» (flattenDispatch (fuel + 1)) (Term.list forest.encode) depth.encode =
      .ok (flattenResult (boundedLeaves forest depth)) :=
  production_flatten_visits_leaves _ _ _ _ (bounded_walk fuel forest depth)

end Elixir.BeamJQ.ArithmeticLawsTest
