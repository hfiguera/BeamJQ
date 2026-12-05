module

public import Elixir.BeamJQ.Evaluator.FlattenWorklist

@[expose] public section

namespace Elixir.BeamJQ.FlattenLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Evaluator.FlattenWorklist

def arrayTerm (items : List Term) : Term := .tuple #[.atom "array", Term.list items]
def flattenResult (items : List Term) : Term := .tuple #[.atom "ok", arrayTerm items]
def work (items : List Term) (depth : Term) : Term := .tuple #[Term.list items, depth]
def branchResult (children : List Term) (depth : Term) : Term :=
  .tuple #[.atom "ok", Term.list children, depth]

-- Every open array contributes its leaves before any later sibling.
inductive FlattenItems (dispatch : Dispatcher) (decrease : Term) : Term → List Term → List Term → Prop
  | empty {depth : Term} : FlattenItems dispatch decrease depth [] []
  | leaf {depth item : Term} {later leaves : List Term}
      (observed : «descend/3» dispatch item depth decrease = .ok (.atom "leaf"))
      (siblings : FlattenItems dispatch decrease depth later leaves) :
      FlattenItems dispatch decrease depth (item :: later) (item :: leaves)
  | branch {depth childDepth item : Term} {children later childLeaves siblingLeaves : List Term}
      (observed : «descend/3» dispatch item depth decrease = .ok (branchResult children childDepth))
      (nested : FlattenItems dispatch decrease childDepth children childLeaves)
      (siblings : FlattenItems dispatch decrease depth later siblingLeaves) :
      FlattenItems dispatch decrease depth (item :: later) (childLeaves ++ siblingLeaves)

theorem flatten_keeps_sibling_order (dispatch : Dispatcher) (decrease depth : Term) (items leaves : List Term)
    (walk : FlattenItems dispatch decrease depth items leaves) (pending : Term) (reversed : List Term) :
    «collect/3» dispatch (.cons (work items depth) pending) (Term.list reversed) decrease =
      «collect/3» dispatch pending (Term.list (leaves.reverse ++ reversed)) decrease := by
  induction walk generalizing pending reversed with
  | empty =>
    conv => lhs; unfold «collect/3»
    rfl
  | @leaf depth item later leaves observed _ ih =>
    conv => lhs; unfold «collect/3»; dsimp only [work, Term.list]
    simp only [Lynx.Except.pure_eq_ok, observed, Lynx.Except.ok_bind]
    change «collect/3» dispatch (.cons (work later depth) pending) (Term.list (item :: reversed)) decrease = _
    rw [ih pending (item :: reversed)]
    simp [List.reverse_cons, List.append_assoc]
  | branch observed _ _ flattenChildren flattenSiblings =>
    conv => lhs; unfold «collect/3»; dsimp only [work, Term.list]
    simp only [Lynx.Except.pure_eq_ok, observed, Lynx.Except.ok_bind]
    change «collect/3» dispatch (.cons (work _ _) (.cons (work _ _) pending)) (Term.list reversed) decrease = _
    rw [flattenChildren, flattenSiblings]
    simp [List.reverse_append, List.append_assoc]

private theorem reverse_into (items tail : List Term) :
    Erlang.lists.«reverse/2» (Term.list items) (Term.list tail) = .ok (Term.list (items.reverse ++ tail)) := by
  induction items generalizing tail with
  | nil => rfl
  | cons item rest ih =>
    simpa [Term.list, Erlang.lists.«reverse/2», List.reverse_cons, List.append_assoc] using ih (item :: tail)

theorem flatten_visits_leaves_in_order (dispatch : Dispatcher) (decrease depth : Term) (items leaves : List Term)
    (walk : FlattenItems dispatch decrease depth items leaves) :
    «run/3» dispatch (Term.list items) depth decrease = .ok (flattenResult leaves) := by
  unfold «run/3»
  change «collect/3» dispatch (.cons (work items depth) .nil) (Term.list []) decrease = _
  rw [flatten_keeps_sibling_order _ _ _ _ _ walk]
  have result := reverse_into leaves.reverse []
  change «collect/3» dispatch .nil (Term.list (leaves.reverse ++ [])) decrease = _
  unfold «collect/3»
  simp only [List.append_nil] at result ⊢
  rw [result, Lynx.Except.ok_bind]
  simp [flattenResult, arrayTerm]

def flattenError (reason : Term) : Term := .tuple #[.atom "error", reason]

inductive FlattenFailure (dispatch : Dispatcher) (decrease reason : Term) : Term → List Term → Prop
  | failed {depth item : Term} {later : List Term}
      (observed : «descend/3» dispatch item depth decrease = .ok (flattenError reason)) :
      FlattenFailure dispatch decrease reason depth (item :: later)
  | afterLeaf {depth item : Term} {later : List Term}
      (observed : «descend/3» dispatch item depth decrease = .ok (.atom "leaf"))
      (failure : FlattenFailure dispatch decrease reason depth later) :
      FlattenFailure dispatch decrease reason depth (item :: later)
  | insideBranch {depth childDepth item : Term} {children later : List Term}
      (observed : «descend/3» dispatch item depth decrease = .ok (branchResult children childDepth))
      (failure : FlattenFailure dispatch decrease reason childDepth children) :
      FlattenFailure dispatch decrease reason depth (item :: later)
  | afterBranch {depth childDepth item : Term} {children later leaves : List Term}
      (observed : «descend/3» dispatch item depth decrease = .ok (branchResult children childDepth))
      (nested : FlattenItems dispatch decrease childDepth children leaves)
      (failure : FlattenFailure dispatch decrease reason depth later) :
      FlattenFailure dispatch decrease reason depth (item :: later)

theorem flatten_returns_first_error (dispatch : Dispatcher) (decrease depth reason : Term) (items : List Term)
    (walk : FlattenFailure dispatch decrease reason depth items) (pending : Term) (reversed : List Term) :
    «collect/3» dispatch (.cons (work items depth) pending) (Term.list reversed) decrease =
      .ok (flattenError reason) := by
  induction walk generalizing pending reversed with
  | failed observed =>
    conv => lhs; unfold «collect/3»; dsimp only [work, Term.list]
    simp only [Lynx.Except.pure_eq_ok, observed, Lynx.Except.ok_bind, flattenError]
  | @afterLeaf depth item later observed _ ih =>
    conv => lhs; unfold «collect/3»; dsimp only [work, Term.list]
    simp only [Lynx.Except.pure_eq_ok, observed, Lynx.Except.ok_bind]
    exact ih pending (item :: reversed)
  | insideBranch observed _ ih =>
    conv => lhs; unfold «collect/3»; dsimp only [work, Term.list]
    simp only [Lynx.Except.pure_eq_ok, observed, Lynx.Except.ok_bind]
    exact ih _ reversed
  | afterBranch observed nested _ ih =>
    conv => lhs; unfold «collect/3»; dsimp only [work, Term.list]
    simp only [Lynx.Except.pure_eq_ok, observed, Lynx.Except.ok_bind]
    change «collect/3» dispatch (.cons (work _ _) (.cons (work _ _) pending)) (Term.list reversed) decrease = _
    rw [flatten_keeps_sibling_order _ _ _ _ _ nested]
    exact ih _ _

def unbounded : Term := .atom "unbounded"

theorem unbounded_opens_lists (dispatch : Dispatcher) (decrease : Term) (children : List Term) :
    «descend/3» dispatch (Term.list children) unbounded decrease = .ok (branchResult children unbounded) := by
  cases children <;> unfold «descend/3» <;> rfl

theorem unbounded_opens_tagged_arrays (dispatch : Dispatcher) (decrease : Term) (children : List Term) :
    «descend/3» dispatch (arrayTerm children) unbounded decrease = .ok (branchResult children unbounded) := by
  conv => lhs; unfold «descend/3»
  exact unbounded_opens_lists _ _ _

end Elixir.BeamJQ.FlattenLawsTest
