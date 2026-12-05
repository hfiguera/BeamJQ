module

public import Elixir.BeamJQ.ArraySearchLawsTest
public import SearchModel
public import Erlang.program

@[expose] public section

namespace Elixir.BeamJQ.ArraySearchLawsTest

open Lynx (Dispatcher Term)
open Elixir.BeamJQ.Evaluator.ArraySearch
open Erlang.erlang

theorem finds_single_value_law (depth : Nat) (value : Term) :
    Lynx.apply «search_finds_the_only_value:ensures/1» Erlang.program.fun_table depth value = .ok Term.true := by
  let dispatch := Dispatcher.ofTable Erlang.program.fun_table depth
  let compare := Term.function false "Elixir.BeamJQ.ArraySearchLawsTest" "equal" 2 #[]
  have result : probe dispatch (.tuple #[value]) value compare 0 = .ok (.atom "eq") := by
    change dispatch.pure compare #[value, value] = _
    unfold dispatch compare
    rw [Erlang.program.«Elixir.BeamJQ.ArraySearchLawsTest:equal/2».pure]
    rfl
  unfold Lynx.apply «search_finds_the_only_value:ensures/1»
  change («seek/5» dispatch (.tuple #[value]) value compare (.integer 0) (.integer 1) >>= _) = _
  rw [seek_probes_midpoint _ _ _ _ _ _ (by omega) (by omega)]
  change ((probe dispatch (.tuple #[value]) value compare 0 >>=
    afterProbe dispatch (.tuple #[value]) value compare 0 0 1) >>= _) = _
  rw [result, Lynx.Except.ok_bind]
  rfl

end Elixir.BeamJQ.ArraySearchLawsTest
