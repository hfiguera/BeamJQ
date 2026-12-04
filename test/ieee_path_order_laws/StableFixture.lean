module

public import FourPathSort
public import Elixir.BeamJQ.IEEEPathOrderLawsTest
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.IEEEPathOrderLawsTest

open Lynx (Term Dispatcher)
open Erlang.lists
open Erlang.erlang

def orderedFrom (d : Dispatcher) (cmp : Term) : Term → List Term → Prop
  | _, [] => True
  | previous, first :: rest =>
    d.pure cmp #[previous, first] = .ok Term.true ∧ orderedFrom d cmp first rest

private theorem reverse_into (items tail : List Term) :
    «reverse/2» (Term.list items) (Term.list tail) = .ok (Term.list (items.reverse ++ tail)) := by
  induction items generalizing tail with
  | nil => rfl
  | cons first rest ih =>
    simpa [Term.list, «reverse/2», List.reverse_cons, List.append_assoc] using ih (first :: tail)

private theorem leaves_ascending_run (d : Dispatcher) (cmp : Term)
    (rest : List Term) (previous before : Term) (reversed : List Term)
    (ordered : orderedFrom d cmp previous rest) :
    «fsplit_1/6» d previous before cmp (Term.list rest) (Term.list reversed) .nil =
      .ok (Term.list (reversed.reverse ++ before :: previous :: rest)) := by
  induction rest generalizing previous before reversed with
  | nil =>
    unfold «fsplit_1/6» «rfmergel/4»
    change («reverse/2» (Term.list (previous :: before :: reversed)) (Term.list []) >>= fun sorted =>
      «fmergel/4» d (.cons sorted .nil) .nil cmp (.atom "asc")) = _
    rw [reverse_into (previous :: before :: reversed) [], Lynx.Except.ok_bind]
    unfold «fmergel/4»
    simp [List.reverse_cons, List.append_assoc]
  | cons next rest ih =>
    obtain ⟨compared, later⟩ := ordered
    conv => lhs; unfold «fsplit_1/6»
    simpa [Term.list, compared, Term.true, List.reverse_cons, List.append_assoc] using
      ih next previous (before :: reversed) later

theorem otp_sort_leaves_nondecreasing_input_in_order (d : Dispatcher) (cmp first second : Term)
    (rest : List Term) (ordered : orderedFrom d cmp first (second :: rest)) :
    «sort/2» d cmp (Term.list (first :: second :: rest)) = .ok (Term.list (first :: second :: rest)) := by
  obtain ⟨compared, later⟩ := ordered
  unfold «sort/2»
  simpa [Term.list, compared, Term.true] using leaves_ascending_run d cmp rest second first [] later

def entry (key : Int) (value : Term) : Term := .tuple #[.integer key, value]
def keyedEntries (items : List (Int × Term)) : Term :=
  Term.list (items.map fun (key, value) => entry key value)
def keyComparator : Term := .function false "Elixir.BeamJQ.IEEEPathOrderLawsTest" "key_before?" 2 #[]

set_option maxHeartbeats 3000000 in
theorem otp_sort_preserves_four_ties_in_every_input_order (depth : Nat) (first second third fourth : Term)
    (input : List (Int × Term)) (permuted : input.Perm [(2, first), (1, second), (2, third), (1, fourth)]) :
    «sort/2» (Dispatcher.ofTable Erlang.program.fun_table depth) keyComparator (keyedEntries input) =
      .ok (keyedEntries ((input.filter (·.1 == 1)) ++ (input.filter (·.1 == 2)))) := by
  have compared (key other : Int) (a b : Term) :
      (Dispatcher.ofTable Erlang.program.fun_table depth).pure keyComparator #[entry key a, entry other b] =
        «=</2» (.integer key) (.integer other) := by
    unfold keyComparator
    rw [Erlang.program.«Elixir.BeamJQ.IEEEPathOrderLawsTest:key_before?/2».pure]
    rfl
  cases_four_permutation input using permuted <;>
    simp only [keyedEntries, List.map_cons, List.map_nil, Term.list, «sort/2», «fsplit_1/6», «fsplit_1_1/7»,
      «fsplit_2/6», «fsplit_2_1/7», «fmergel/4», «rfmergel/4», «fmerge2_1/5», «fmerge2_2/5»,
      «rfmerge2_1/5», «rfmerge2_2/5», «reverse/2», Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind,
      compared, «=</2», Term.true, Term.false, «==/2», Lynx.Except.guard_wf] <;> rfl

theorem otp_interleaved_ties_law (depth : Nat) (first second third fourth : Term) :
    Lynx.apply «otp_sort_keeps_interleaved_ties:ensures/4» Erlang.program.fun_table depth first second third fourth =
      .ok Term.true := by
  let d := Dispatcher.ofTable Erlang.program.fun_table depth
  have sorted : «sort/2» d keyComparator (Term.list [entry 2 first, entry 1 second, entry 2 third, entry 1 fourth]) =
      .ok (Term.list [entry 1 second, entry 1 fourth, entry 2 first, entry 2 third]) :=
    otp_sort_preserves_four_ties_in_every_input_order depth first second third fourth _ (.refl _)
  unfold Lynx.apply «otp_sort_keeps_interleaved_ties:ensures/4»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («sort/2» d keyComparator (Term.list [entry 2 first, entry 1 second, entry 2 third, entry 1 fourth]) >>= _) = _
  rw [sorted, Lynx.Except.ok_bind]
  simp [entry, «=:=/2»]

end Elixir.BeamJQ.IEEEPathOrderLawsTest
