module

public import IntegerPaths
public import SortedArrays

@[expose] public section

namespace Elixir.BeamJQ.ObjectDeletionLawsTest

open Lynx (Term Exception)
open Erlang.erlang
open Elixir.BeamJQ.Path

theorem sorts_then_traverses (unrelated first second third suffix size : Term)
    (required : «unsorted_nested_aliases:requires/6» unrelated first second third suffix size = .ok Term.true) :
    «unsorted_nested_aliases:ensures/6» unrelated first second third suffix size = .ok Term.true := by
  have ordered := sequential_alias_law unrelated first second third suffix size required
  let input : List (Bool × List Int) := [(false, [1, 1]), (false, [0]), (false, [-1, 0])]
  let output : List (Bool × List Int) := [(false, [-1, 0]), (false, [0]), (false, [1, 1])]
  have model : mergeAll lex (input.map fun item => [item]) = output := by
    simp [input, output, mergeAll, mergePairs, lex, List.compareLex, Int.compare_eq_ite_lt]
  have computed := integer_sort_correct input
  rw [model] at computed
  let root := arrayList [unrelated, array (.cons first (.cons second (.cons third suffix)))]
  let expected := success (arrayList [array (.cons second suffix)]) true
  unfold «unsorted_nested_aliases:ensures/6» «delete_mixed/2»
  change (do
    let actual ← (do
      let paths ← Elixir.BeamJQ.PathOrder.«sort/1» (encoded entry input)
      «delete_sorted/2» root paths)
    «=:=/2» actual expected) = .ok Term.true
  rw [computed, Lynx.Except.ok_bind]
  exact ordered

end Elixir.BeamJQ.ObjectDeletionLawsTest
