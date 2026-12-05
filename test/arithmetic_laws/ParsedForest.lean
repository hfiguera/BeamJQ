module

public import BoundedForest
public import SourceDepth

@[expose] public section

namespace Elixir.BeamJQ.ArithmeticLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Decimal Elixir.BeamJQ.DecimalInputLawsTest
open Elixir.BeamJQ.FlattenLawsTest Elixir.BeamJQ.Evaluator.FlattenWorklist
open Erlang.erlang

def rootLeaves : Forest → Option BoundedDepth → List Term
  | .empty, _ => []
  | .leaf value later, next => value.encode :: rootLeaves later next
  | .array tagged children later, next =>
    match next with
    | none => (if tagged then arrayTerm children.encode else Term.list children.encode) :: rootLeaves later next
    | some depth => boundedLeaves children depth ++ rootLeaves later next

private theorem initial_array_step (fuel : Nat) (current result : Term) (children : List Term)
    (tagged : Bool)
    (step : «descend/3» (flattenDispatch (fuel + 1)) (Term.list children) current depthCallback = .ok result) :
    «descend/3» (flattenDispatch (fuel + 1))
      (if tagged then arrayTerm children else Term.list children) current depthCallback = .ok result := by
  cases tagged
  · exact step
  · change «descend/3» (flattenDispatch (fuel + 1)) (arrayTerm children) current depthCallback = _
    conv => lhs; unfold «descend/3»
    exact step

theorem walk_with_initial_step (fuel : Nat) (forest : Forest) (current : Term)
    (next : Option BoundedDepth)
    (step : ∀ children : List Term,
      «descend/3» (flattenDispatch (fuel + 1)) (Term.list children) current depthCallback =
        .ok (match next with
          | none => .atom "leaf"
          | some depth => branchResult children depth.encode)) :
    FlattenItems (flattenDispatch (fuel + 1)) depthCallback current forest.encode (rootLeaves forest next) := by
  induction forest with
  | empty => exact .empty
  | leaf value later walk =>
    exact .leaf (flatten_keeps_nonarray_leaf _ _ _ value) walk
  | array tagged children later childWalk siblingWalk =>
    let item := if tagged then arrayTerm children.encode else Term.list children.encode
    change FlattenItems (flattenDispatch (fuel + 1)) depthCallback current (item :: later.encode) _
    cases next with
    | none =>
      exact .leaf (initial_array_step fuel current _ _ tagged (step children.encode)) siblingWalk
    | some depth =>
      exact .branch (initial_array_step fuel current _ _ tagged (step children.encode))
        (bounded_walk fuel children depth) siblingWalk

private theorem decimal_zero_keeps_nested_array (fuel : Nat) (spelling : DecimalSpelling)
    (leaf : Elixir.BeamJQ.Flatten.«decrease/1» (flattenDispatch fuel) spelling.result = .ok (.atom "leaf"))
    (children : List Term) :
    «descend/3» (flattenDispatch (fuel + 1)) (Term.list children) spelling.result depthCallback =
      .ok (.atom "leaf") := by
  have callback : (flattenDispatch (fuel + 1)).pure depthCallback #[spelling.result] =
      .ok (.atom "leaf") := by
    unfold flattenDispatch depthCallback
    rw [Erlang.program.«Elixir.BeamJQ.Flatten:decrease/1».pure]
    exact leaf
  obtain ⟨coefficient, exponent, sign, cache, shape⟩ := spelling.result_has_decimal_shape
  rw [shape] at callback ⊢
  cases children <;> unfold «descend/3» <;>
    simp only [Term.list, «is_list/1», Lynx.Except.guard_ok, Term.true, Lynx.Except.pure_eq_ok,
      decimalRepresentation] at callback ⊢
  all_goals rw [callback]; rfl

theorem flatten_any_forest_at_accepted_decimal_depth (fuel : Nat) (source : Term)
    (binary : «is_binary/1» source = .ok Term.true)
    (accepted : «decimal_source?/1» source = .ok Term.true) :
    ∃ spelling : DecimalSpelling,
      let order := parsedDepthOrder spelling.digits spelling.scale (negativeSign spelling.bytes)
      «parse/1» source = .ok (parsedValue spelling.result) ∧
        (order = .atom "eq" → ∀ forest : Forest,
          Elixir.BeamJQ.Flatten.«run/2» (flattenDispatch (fuel + 1)) (Term.list forest.encode) spelling.result =
            .ok (flattenResult (rootLeaves forest none))) ∧
        (order = .atom "gt" → ∀ converted : Term.FiniteFloat, spelling.binary64 = .ok (.float converted) →
          ∀ forest : Forest,
            Elixir.BeamJQ.Flatten.«run/2» (flattenDispatch (fuel + 1)) (Term.list forest.encode) spelling.result =
              .ok (flattenResult (rootLeaves forest (some (afterSubtractingOne converted))))) := by
  obtain ⟨spelling, _, parsed, _, stops, descends⟩ :=
    accepted_source_orders_depth_and_takes_its_first_step fuel source binary accepted
  refine ⟨spelling, parsed, ?_, ?_⟩
  · intro order forest
    exact production_flatten_visits_leaves _ _ _ _
      (walk_with_initial_step fuel forest spelling.result none (decimal_zero_keeps_nested_array fuel spelling (stops order)))
  · intro order converted decoded forest
    apply production_flatten_visits_leaves
    apply walk_with_initial_step
    intro children
    change _ = Except.ok (branchResult children (afterSubtractingOne converted).encode)
    rw [after_subtracting_one_encodes_the_decrement]
    exact descends children converted order decoded

end Elixir.BeamJQ.ArithmeticLawsTest
