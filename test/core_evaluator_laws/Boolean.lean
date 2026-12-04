module

public import Streaming
public import Elixir.BeamJQ.Compiler
public import Elixir.BeamJQ.CoreEvaluatorLawsTest

@[expose] public section

namespace Elixir.BeamJQ.CoreEvaluatorLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Compiler

def andTrace (left right : Trace) : Trace :=
  left.bind fun value =>
    if jqTruthy value then right.bind (fun output => .yield (truthValue (jqTruthy output)) .done)
    else .yield Term.false .done

def orTrace (left right : Trace) : Trace :=
  left.bind fun value =>
    if jqTruthy value then .yield Term.true .done
    else right.bind (fun output => .yield (truthValue (jqTruthy output)) .done)

def loweredAnd (left right : StreamFilter) : StreamFilter :=
  .conditional left (.pipe right (.boolean false)) (.literal Term.false)

def loweredOr (left right : StreamFilter) : StreamFilter :=
  .conditional left (.literal Term.true) (.pipe right (.boolean false))

theorem compiler_and_semantics (left right : StreamFilter) (input : Term) :
    «infix_filter/3» (.atom "and") left.encode right.encode = .ok (loweredAnd left right).encode ∧
    meaning (loweredAnd left right) input = andTrace (meaning left input) (meaning right input) :=
  ⟨rfl, rfl⟩

theorem compiler_or_semantics (left right : StreamFilter) (input : Term) :
    «infix_filter/3» (.atom "or") left.encode right.encode = .ok (loweredOr left right).encode ∧
    meaning (loweredOr left right) input = orTrace (meaning left input) (meaning right input) :=
  ⟨rfl, rfl⟩

-- Even if the right-hand filter begins by requesting input, its effects
-- are absent when a left-hand value short-circuits the operator.
theorem and_skips_false_branch (value : Term) (right : Trace) (falsey : jqTruthy value = false) :
    andTrace (.yield value .done) right = .yield Term.false .done := by
  simp [andTrace, Trace.bind, Trace.append, falsey]

theorem or_skips_true_branch (value : Term) (right : Trace) (truthy : jqTruthy value = true) :
    orTrace (.yield value .done) right = .yield Term.true .done := by
  simp [orTrace, Trace.bind, Trace.append, truthy]

theorem lowers_booleans_law (left right : Term) :
    «lowers_booleans:ensures/2» left right = .ok Term.true := by
  simp [«lowers_booleans:ensures/2», «infix_filter/3», Erlang.erlang.«=:=/2», Term.true]

end Elixir.BeamJQ.CoreEvaluatorLawsTest
