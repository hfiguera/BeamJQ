module

public import Elixir.BeamJQ.Verification.N07LawsTest
import all Lynx.Modules.Erlang.erlang.Conversions

@[expose] public section

namespace Elixir.BeamJQ.Verification.N07LawsTest

open Lynx (Term)
open Elixir.BeamJQ.RuntimeError Erlang.erlang

theorem selector_diagnostics (item field : Term) :
    «forbidden_update_and_delete_diagnostics_use_the_operand_types:ensures/2» item field =
      .ok Term.true := by
  simp [«forbidden_update_and_delete_diagnostics_use_the_operand_types:ensures/2»,
    «invalid_path_update/2», «invalid_path_delete/2», «invalid_deletion_path/1», Elixir.BeamJQ.Value.«type/1»,
    «is_number/1», «is_list/1», «is_tuple/1», «is_boolean/1», Lynx.Term.getMapKeys,
    Lynx.Except.andAlso, Lynx.Except.orElse, «=:=/2», «iolist_to_binary/1», Lynx.Conversions.iodataBytes,
    Elixir.BeamJQ.RuntimeError.lynx_literal_jfheivro]
  exact Term.compareExact_self _

theorem path_depth_diagnostic (path : Term)
    (required : «path_depth_validation_uses_the_exact_limit:requires/1» path = .ok Term.true) :
    «path_depth_validation_uses_the_exact_limit:ensures/1» path = .ok Term.true := by
  unfold «path_depth_validation_uses_the_exact_limit:requires/1» at required
  obtain ⟨measured, pathLength, isInt⟩ := (Lynx.Except.bind_eq_ok _ _ _).mp required
  cases measured <;> simp [«is_integer/1», Term.true, Term.false] at isInt
  rename_i count
  by_cases allowed : count ≤ 10000 <;>
    simp [«path_depth_validation_uses_the_exact_limit:ensures/1», Elixir.BeamJQ.Path.«validate_depth/1»,
      Elixir.BeamJQ.Path.«error/1», pathLength, «=</2_integers», «>/2_integers», «=:=/2»,
      Lynx.Except.andAlso, Term.getMapKeys, Term.true, Term.false, allowed]

end Elixir.BeamJQ.Verification.N07LawsTest
