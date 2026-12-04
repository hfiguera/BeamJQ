module

public import IntegerPathOrder
public import Observation
import all Init.Data.List.Sort.Basic

@[expose] public section

namespace Elixir.BeamJQ.ObjectDeletionLawsTest

open Lynx (Term)
open Erlang.erlang
open Elixir.BeamJQ.PathOrder

def lex (left right : Bool × List Int) : Bool :=
  (List.compareLex compare left.2 right.2).isLE

private theorem lex_trans (a b c : Bool × List Int) : lex a b → lex b c → lex a c :=
  Std.TransCmp.isLE_trans (cmp := List.compareLex (compare : Int → Int → Ordering))

private theorem lex_total (a b : Bool × List Int) : lex a b || lex b a := by
  unfold lex
  rw [← Std.OrientedCmp.isGE_eq_isLE (cmp := List.compareLex (compare : Int → Int → Ordering))]
  cases List.compareLex compare b.2 a.2 <;> rfl

theorem integer_sort_correct (input : List (Bool × List Int)) :
    «sort/1» (encoded entry input) =
      .ok (encoded entry (mergeAll lex (input.map fun item => [item]))) := by
  obtain ⟨output, evaluated, _, _, _, rfl⟩ :=
    sort_ordered_correct entry lex lex_trans lex_total input (fun a _ b _ => integer_before a b)
  unfold «sort/1»
  simpa [eligible_integer_paths input, Term.true] using evaluated

theorem sorts_signed_law (value : Term)
    (required : «sorts_unsigned_and_signed_paths:requires/1» value = .ok Term.true) :
    «sorts_unsigned_and_signed_paths:ensures/1» value = .ok Term.true := by
  unfold «sorts_unsigned_and_signed_paths:requires/1» at required
  cases value <;> simp [«is_integer/1», Term.true] at required
  rename_i value
  let input : List (Bool × List Int) :=
    [(false, [0, value]), (true, [0]), (false, [1, value]), (false, [0]), (false, [-1, value])]
  let expected : List (Bool × List Int) :=
    [(false, [-1, value]), (true, [0]), (false, [0]), (false, [0, value]), (false, [1, value])]
  have model : mergeAll lex (input.map fun item => [item]) = expected := by
    simp [input, expected, mergeAll, mergePairs, lex, List.compareLex, Int.compare_eq_ite_lt]
  unfold «sorts_unsigned_and_signed_paths:ensures/1»
  change (do let actual ← «sort/1» (encoded entry input); «=:=/2» actual (encoded entry expected)) = .ok Term.true
  rw [integer_sort_correct, model, Lynx.Except.ok_bind]
  simp [«=:=/2»]

end Elixir.BeamJQ.ObjectDeletionLawsTest
