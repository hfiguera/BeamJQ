module

public import TraceVisit
public import Elixir.BeamJQ.Evaluator.Assignment

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Evaluator.Core
open Elixir.BeamJQ.Evaluator.Assignment
open Erlang.erlang

def compoundFrame (operator target root : Term) : Term :=
  .tuple #[.atom "compound_value", operator, target, root]

noncomputable def compoundFilter (operator value : Term) : Term := by
  classical
  let literal : Term := .tuple #[.atom "literal", value]
  exact if operator = .atom "alternative" then .tuple #[.atom "alternative", .atom "identity", literal]
  else .tuple #[.atom "binary", operator, .atom "identity", literal]

theorem compound_frame_law (operator target root : Term) :
    «compound_remembers_original_root:ensures/3» operator target root = .ok Term.true := by
  simp [«compound_remembers_original_root:ensures/3», «compound_frame/3», «=:=/2»]

theorem compound_update_compiles (operator value : Term) :
    «compound_update/2» operator value = .ok (compoundFilter operator value) := by
  unfold «compound_update/2» compoundFilter
  split <;> simp_all

theorem compound_binds_one_rhs_law (operator value : Term) :
    «compound_binds_one_rhs:ensures/2» operator value = .ok Term.true := by
  rw [«compound_binds_one_rhs:ensures/2», compound_update_compiles]
  by_cases alternate : operator = .atom "alternative"
  · subst operator
    simp [compoundFilter, «=:=/2», Term.true]
  · have no : «=:=/2» operator (.atom "alternative") = .ok Term.false := by
      simp [«=:=/2», alternate]
    simp only [no]
    simp [compoundFilter, «=:=/2», alternate, Term.false]

-- The right side is evaluated once per original input. Each yielded operand
-- starts a fresh path pass with the saved root and a literal update operand.
theorem compound_pass_order (right : Term → Trace) (runPaths : Term → Term → Term → Trace)
    (target operator root : Term) (source : List Term) :
    «compound_frame/3» operator target root = .ok (compoundFrame operator target root) ∧
    ((right root).bind (fun value => runPaths target root (compoundFilter operator value))).consume source =
      visitTrace (fun value remaining =>
        (runPaths target root (compoundFilter operator value)).consume remaining) (right root) source :=
  ⟨rfl, bind_threads_source _ _ _⟩

def compoundAlternative (current operand : Term) : Trace :=
  (meaning (.identity : StreamFilter) current).bind fun value =>
    if jqTruthy value then .yield value .done else meaning (.literal operand) current

theorem compound_alternative_result (current operand : Term) (source : List Term) :
    «compound_update/2» (.atom "alternative") operand =
      .ok (.tuple #[.atom "alternative", .atom "identity", .tuple #[.atom "literal", operand]]) ∧
    (compoundAlternative current operand).consume source =
      ([if jqTruthy current then current else operand], source) := by
  constructor
  · rfl
  · cases truthy : jqTruthy current <;> simp [compoundAlternative, meaning, Trace.bind,
      Trace.append, Trace.consume, truthy]

end Elixir.BeamJQ.CoreEvaluatorLawsTest
