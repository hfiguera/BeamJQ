module

public import MixedComparison
public import Windows

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Term)
open Elixir.BeamJQ.Comparison
open Elixir.BeamJQ.Evaluator.Matching
open Elixir.BeamJQ.MatchingLawsTest
open Elixir.BeamJQ.ObjectDeletionLawsTest (orderTerm)
open Erlang.erlang

def numericMatches (model : NumericOrder Numeric) (left right : Numeric) : Bool :=
  model.compare left right == .eq

theorem numeric_equality_matches (model : NumericOrder Numeric) (left right : Numeric) :
    «equal_bounded/2» (model.encode left) (model.encode right) =
      .ok (flag (numericMatches model left right)) := by
  have order : «compare/4» (model.encode left) (model.encode right) (.integer 0) (.atom "equality") =
      .ok (orderTerm (model.compare left right)) := by
    rw [«compare/4»]
    simp [«/=/2», «>/2_integers», model.rank, «same_type/5», model.compares, Term.true, Term.false]
  unfold «equal_bounded/2»
  rw [order, Lynx.Except.ok_bind]
  unfold numericMatches
  cases model.compare left right <;> rfl

def equalityCallback : Term :=
  .function true "Elixir.BeamJQ.Comparison" "equal_bounded" 2 #[]

theorem numeric_equality_callback (depth : Nat) (model : NumericOrder Numeric) (left right : Numeric) :
    (comparisonDispatch depth).pure equalityCallback #[model.encode left, model.encode right] =
      .ok (flag (numericMatches model left right)) := by
  unfold comparisonDispatch equalityCallback
  rw [Erlang.program.«Elixir.BeamJQ.Comparison:equal_bounded/2».pure]
  exact numeric_equality_matches model left right

theorem numeric_indices_match_windows (depth : Nat) (model : NumericOrder Numeric)
    (items : List Numeric) (first : Numeric) (pattern : List Numeric) :
    «indices/5» (comparisonDispatch depth) (Term.list (items.map model.encode))
      (Term.list ((first :: pattern).map model.encode)) (.integer 0) .nil equalityCallback =
      .ok (indicesResult (positions (numericMatches model) (first :: pattern) items 0)) :=
  indices_checks_every_offset (comparisonDispatch depth) equalityCallback model.encode
    (numericMatches model) (numeric_equality_callback depth model) items first pattern 0 []

theorem numeric_indices_law (depth : Nat) :
    Lynx.apply «numeric_indices_find_overlaps_and_reject_nan:ensures/0» Erlang.program.fun_table depth =
      .ok Term.true := by
  let one : MixedNumber := .wrapped ⟨false, 1023, 0⟩
  let items : List MixedNumber := [bareOne, bareOne, one, .nan]
  let input := Term.list (items.map mixedOrder.encode)
  let overlapping := Term.list ([one, bareOne].map mixedOrder.encode)
  let nan := Term.list ([MixedNumber.nan].map mixedOrder.encode)
  have expected : positions (numericMatches mixedOrder) [one, bareOne] items 0 = [.integer 0, .integer 1] := by
    simp [positions, prefixMatches, numericMatches, mixedOrder, mixedNumericOrder, MixedNumber.double,
      doubleOrder, DoubleKey.ofRounding, floatOrder, compareOfLessAndEq, items, one, bareOne]
  have overlaps :
      «indices/5» (comparisonDispatch depth) input overlapping (.integer 0) .nil equalityCallback =
        .ok (indicesResult [.integer 0, .integer 1]) := by
    simpa only [expected] using numeric_indices_match_windows depth mixedOrder items one [bareOne]
  have noNaN :
      «indices/5» (comparisonDispatch depth) input nan (.integer 0) .nil equalityCallback =
        .ok (indicesResult []) :=
    numeric_indices_match_windows depth mixedOrder items .nan []
  unfold Lynx.apply «numeric_indices_find_overlaps_and_reject_nan:ensures/0»
  change («indices/5» (comparisonDispatch depth) input overlapping (.integer 0) .nil equalityCallback >>= _) = _
  rw [overlaps, Lynx.Except.ok_bind]
  change («indices/5» (comparisonDispatch depth) input nan (.integer 0) .nil equalityCallback >>= _) = _
  rw [noNaN]
  rfl

end Elixir.BeamJQ.IEEEPathOrderLawsTest
