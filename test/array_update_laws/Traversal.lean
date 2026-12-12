module

public import Elixir.BeamJQ.ArrayUpdateLawsTest
public import Elixir.BeamJQ.Evaluator.ArrayUpdate
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.ArrayUpdateLawsTest

open Lynx (Term Dispatcher)
open Elixir.BeamJQ.Evaluator.ArrayUpdate

-- Each callback sees the original index and the cursor left by its predecessor.
-- The specification lists survivors in output order, without an accumulator.
inductive Edits (d : Dispatcher) (step : Term) :
    List Term → Int → Term → List Term → Term → Option Term → Prop
  | done {i source} : Edits d step [] i source [] source none
  | keep {x xs i source value next ys final error}
      (seen : d.pure step #[x, .integer i, source] =
        .ok (.tuple #[.atom "keep", value, next]))
      (later : Edits d step xs (i + 1) next ys final error) :
      Edits d step (x :: xs) i source (value :: ys) final error
  | drop {x xs i source next ys final error}
      (seen : d.pure step #[x, .integer i, source] = .ok (.tuple #[.atom "drop", next]))
      (later : Edits d step xs (i + 1) next ys final error) :
      Edits d step (x :: xs) i source ys final error
  | failed {x xs i source reason next}
      (seen : d.pure step #[x, .integer i, source] =
        .ok (.tuple #[.tuple #[.atom "error", reason], next])) :
      Edits d step (x :: xs) i source [] next (some reason)

def result (ys : List Term) (source : Term) : Option Term → Term
  | none => .tuple #[.atom "done", .tuple #[.atom "array", Term.list ys], source]
  | some reason => .tuple #[.tuple #[.atom "error", reason], source]

private theorem reverse_into (items tail : List Term) :
    Erlang.lists.«reverse/2» (Term.list items) (Term.list tail) =
      .ok (Term.list (items.reverse ++ tail)) := by
  induction items generalizing tail with
  | nil => rfl
  | cons x xs ih =>
    simpa [Term.list, Erlang.lists.«reverse/2», List.reverse_cons, List.append_assoc] using ih (x :: tail)

theorem collect_edits {d step xs i source ys final error} (rev : List Term)
    (edits : Edits d step xs i source ys final error) :
    «collect/5» d (Term.list xs) (.integer i) source (Term.list rev) step =
      .ok (result (rev.reverse ++ ys) final error) := by
  induction edits generalizing rev with
  | done =>
    unfold «collect/5»
    change (Erlang.lists.«reverse/2» (Term.list rev) (Term.list []) >>= _) = _
    rw [reverse_into rev []]
    rfl
  | keep seen _ ih =>
    unfold «collect/5»
    rw [seen, Lynx.Except.ok_bind]
    simp only [Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind]
    simpa only [Term.list, List.reverse_cons, List.append_assoc, List.singleton_append] using ih (_ :: rev)
  | drop seen _ ih =>
    unfold «collect/5»
    rw [seen, Lynx.Except.ok_bind]
    simp only [Erlang.erlang.«+/2_integers», Lynx.Except.ok_bind]
    exact ih rev
  | failed seen =>
    unfold «collect/5»
    rw [seen, Lynx.Except.ok_bind]
    rfl

theorem three_slots (depth : Nat) (first removed last source : Term) :
    Lynx.apply «deletion_preserves_index_and_cursor:ensures/4» Erlang.program.fun_table
        depth first removed last source = .ok Term.true := by
  let d := Dispatcher.ofTable Erlang.program.fun_table depth
  let step := Term.function false "Elixir.BeamJQ.ArrayUpdateLawsTest" "edit" 3 #[]
  have steps : Edits d step [first, removed, last] 0 source
      [.tuple #[.integer 0, source], .tuple #[.integer 2, removed]] last none := by
    refine .keep (next := first) ?_ (.drop (next := removed) ?_ (.keep (next := last) ?_ .done))
    all_goals
      unfold d step
      rw [Erlang.program.«Elixir.BeamJQ.ArrayUpdateLawsTest:edit/3».pure]
      rfl
  unfold Lynx.apply «deletion_preserves_index_and_cursor:ensures/4»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («collect/5» d (Term.list [first, removed, last]) (.integer 0) source (Term.list []) step >>= _) = _
  rw [collect_edits [] steps, Lynx.Except.ok_bind]
  simp [result, Erlang.erlang.«=:=/2»]

end Elixir.BeamJQ.ArrayUpdateLawsTest
