module

public import Elixir.BeamJQ.ExtremaLawsTest
public import Selection
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.ExtremaLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Evaluator.Extrema

private def tieDispatch (depth : Nat) : Dispatcher :=
  Dispatcher.ofTable Erlang.program.fun_table depth

private def tieFunction : Term := .function false "Elixir.BeamJQ.ExtremaLawsTest" "tie" 2 #[]

private theorem tied_scan (depth : Nat) (mode : Mode) (first second key : Term) :
    «select/4» (tieDispatch depth) mode.encode (Term.list [first, second]) (Term.list [key, key]) tieFunction =
      .ok (selected (match mode with | .minimum => first | .maximum => second)) := by
  let best : Entry := ⟨key, first, 0, 0⟩
  let next : Entry := ⟨key, second, 0, 1⟩
  have compared : (tieDispatch depth).pure tieFunction #[next.key, best.key] = .ok (keyComparison next.rank best.rank) := by
    unfold tieDispatch tieFunction
    rw [Erlang.program.«Elixir.BeamJQ.ExtremaLawsTest:tie/2».pure]
    rfl
  change «scan/5» (tieDispatch depth) mode.encode (.cons next.value .nil) (.cons next.key .nil)
    tieFunction best.pair = _
  rw [scan_cons _ _ _ _ _ _ _ compared]
  cases mode <;> unfold «scan/5» <;> rfl

theorem tied_minimum_law (depth : Nat) (first second key : Term) :
    Lynx.apply «tied_minimum_keeps_first:ensures/3» Erlang.program.fun_table depth first second key = .ok Term.true := by
  unfold Lynx.apply «tied_minimum_keeps_first:ensures/3»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («select/4» (tieDispatch depth) Mode.minimum.encode (Term.list [first, second])
    (Term.list [key, key]) tieFunction >>= _) = _
  rw [tied_scan, Lynx.Except.ok_bind]
  simp [selected, Erlang.erlang.«=:=/2»]

theorem tied_maximum_law (depth : Nat) (first second key : Term) :
    Lynx.apply «tied_maximum_keeps_last:ensures/3» Erlang.program.fun_table depth first second key = .ok Term.true := by
  unfold Lynx.apply «tied_maximum_keeps_last:ensures/3»
  simp only [Lynx.Except.pure_eq_ok, Lynx.Except.ok_bind]
  change («select/4» (tieDispatch depth) Mode.maximum.encode (Term.list [first, second])
    (Term.list [key, key]) tieFunction >>= _) = _
  rw [tied_scan, Lynx.Except.ok_bind]
  simp [selected, Erlang.erlang.«=:=/2»]

end Elixir.BeamJQ.ExtremaLawsTest
