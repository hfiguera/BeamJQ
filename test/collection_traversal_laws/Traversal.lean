module

public import Elixir.BeamJQ.CollectionTraversalLawsTest
public import Elixir.BeamJQ.Evaluator.Add
public import Elixir.BeamJQ.Evaluator.Entries
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.CollectionTraversalLawsTest

open Lynx (Term Dispatcher)
open Erlang.erlang Erlang.lists
open Elixir.BeamJQ.Evaluator.Add Elixir.BeamJQ.Evaluator.Entries

private theorem append_terms (left right : List Term) :
    «++/2» (.list left) (.list right) = .ok (.list (left ++ right)) := by
  induction left with
  | nil => rfl
  | cons first rest ih =>
    change («++/2» (.list rest) (.list right) >>= _) = _
    rw [ih]
    rfl

private def appendFun := Term.function true "erlang" "++" 2 #[]

private theorem join_segments (depth : Nat) (segments : List (List Term)) (tail : List Term) :
    «foldl_1/3» (Dispatcher.ofTable Erlang.program.fun_table depth) appendFun (.list tail)
      (.list (segments.map Term.list)) = .ok (.list (segments.reverse.flatten ++ tail)) := by
  induction segments generalizing tail with
  | nil => rfl
  | cons chunk rest ih =>
    simp only [List.map_cons, Term.list, «foldl_1/3», appendFun, Erlang.program.«erlang:++/2».pure,
      «erlang:++/2», append_terms, Lynx.Except.ok_bind]
    simpa [List.reverse_cons, List.flatten_append, List.append_assoc, appendFun] using ih (chunk ++ tail)

-- The newest segment is the shared tail. Earlier segments are prepended
-- in reverse traversal order without descending into nested values.
theorem finish_segments (depth : Nat) (earlier : List (List Term)) (last : List Term) :
    «finish/1» (Dispatcher.ofTable Erlang.program.fun_table depth)
      (.tuple #[.atom "segments", Term.list (Term.list last :: earlier.map Term.list)]) =
      .ok (.tuple #[.atom "array", Term.list (earlier.reverse.flatten ++ last)]) := by
  cases earlier with
  | nil => rfl
  | cons chunk rest =>
    change («foldl_1/3» (Dispatcher.ofTable Erlang.program.fun_table depth) appendFun
      (.list last) (.list ((chunk :: rest).map Term.list)) >>= _) = _
    rw [join_segments]
    rfl

theorem segment_example (depth : Nat) (x y : Term) :
    Lynx.apply «segments_preserve_order_and_nesting:ensures/2» Erlang.program.fun_table depth x y =
      .ok Term.true := by
  unfold Lynx.apply «segments_preserve_order_and_nesting:ensures/2»
  have result := finish_segments depth [[], [x]] [.list [y]]
  simp only [List.map, Term.list] at result
  simp [result, «=:=/2»]

private theorem reverse_into (values tail : List Term) :
    «reverse/2» (.list values) (.list tail) = .ok (.list (values.reverse ++ tail)) := by
  induction values generalizing tail with
  | nil => rfl
  | cons first rest ih =>
    simpa [Term.list, «reverse/2», List.reverse_cons, List.append_assoc] using ih (first :: tail)

inductive EntryMode where
  | ordered
  | publicMap

def EntryMode.encode : EntryMode → Term
  | .ordered => .atom "ordered"
  | .publicMap => .atom "public"

def numbered (mode : EntryMode) (i : Int) (v : Term) :=
  match mode with
  | .ordered => («entry/2» (.tuple #[.atom "number", .integer i]) v).toOption.getD Term.nil
  | .publicMap => («pair/2» (.integer i) v).toOption.getD Term.nil

def entries (mode : EntryMode) : List Term → Int → List Term
  | [], _ => []
  | x :: xs, i => numbered mode i x :: entries mode xs (i+1)

theorem enumerate_in_order (mode : EntryMode) (xs rev : List Term) (i : Int) :
    «enumerate/4» (.list xs) (.integer i) (.list rev) mode.encode =
      .ok (.list (rev.reverse ++ entries mode xs i)) := by
  induction xs generalizing rev i with
  | nil => unfold «enumerate/4»; exact reverse_into rev []
  | cons x xs ih =>
    have make : «indexed/3» mode.encode (.integer i) x = .ok (numbered mode i x) := by
      cases mode <;> rfl
    simp only [Term.list, «enumerate/4», «+/2_integers», Lynx.Except.ok_bind, make]
    simpa only [Term.list, entries, List.reverse_cons, List.append_assoc, List.singleton_append]
      using ih (numbered mode i x :: rev) (i+1)

theorem entry_example (x y : Term) :
    «entries_keep_the_original_position:ensures/2» x y = .ok Term.true := by
  unfold «entries_keep_the_original_position:ensures/2»
  change («enumerate/4» (.list [x,y]) (.integer 0) (.list []) EntryMode.ordered.encode >>= _) = _
  rw [enumerate_in_order, Lynx.Except.ok_bind]
  simp [entries, numbered, «entry/2», «pair/2», Except.toOption, «=:=/2»]

theorem public_entry_example (x y : Term) :
    «public_entries_keep_the_original_position:ensures/2» x y = .ok Term.true := by
  unfold «public_entries_keep_the_original_position:ensures/2»
  change («enumerate/4» (.list [x,y]) (.integer 0) (.list []) EntryMode.publicMap.encode >>= _) = _
  rw [enumerate_in_order, Lynx.Except.ok_bind]
  simp [entries, numbered, «pair/2», Except.toOption, «=:=/2»]

end Elixir.BeamJQ.CollectionTraversalLawsTest
