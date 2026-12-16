module

public import Elixir.BeamJQ.OptionLawsTest
public import Elixir.BeamJQ.Options

@[expose] public section

namespace Elixir.BeamJQ.OptionLawsTest

open Lynx (Term)
open Lynx.Term.Bitstring
open Elixir.BeamJQ.Options Erlang.erlang

private def option (key : String) (value : Term) : Term := .tuple #[.atom key, value]

private def text (value : String) : Term := .bitstring value.toUTF8 0 (valid_aligned _)

theorem compiler_argument_overrides (named positional : Term) :
    «compiler_keeps_explicit_named_and_positional_arguments:ensures/2» named positional = .ok Term.true := by
  have normalized :
      «compile_options!/1» (Term.list [option "bindings" named, option "arguments" positional]) =
        .ok (Term.list [option "allow_imports" Term.true, option "env" (.atom "system"),
          option "module_paths" .nil, option "source_name" (text "<top-level>"),
          option "bindings" named, option "arguments" positional]) := by cbv
  unfold «compiler_keeps_explicit_named_and_positional_arguments:ensures/2»
  change («compile_options!/1» (Term.list [option "bindings" named, option "arguments" positional]) >>= _) = _
  rw [normalized, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

theorem compiler_environment_overrides (env imports : Term) :
    «compiler_keeps_environment_and_import_overrides:ensures/2» env imports = .ok Term.true := by
  have normalized :
      «compile_options!/1» (Term.list [option "env" env, option "allow_imports" imports]) =
        .ok (Term.list [option "module_paths" .nil, option "source_name" (text "<top-level>"),
          option "bindings" (.map []), option "arguments" .nil, option "env" env,
          option "allow_imports" imports]) := by cbv
  unfold «compiler_keeps_environment_and_import_overrides:ensures/2»
  change («compile_options!/1» (Term.list [option "env" env, option "allow_imports" imports]) >>= _) = _
  rw [normalized, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

theorem ambient_zone_defaults (zone : Term) :
    «stream_defaults_take_the_supplied_ambient_zone:ensures/1» zone = .ok Term.true := by
  have normalized : «stream_options!/2» .nil zone =
      .ok (Term.list [option "null_input" Term.false, option "on_error" (.atom "raise"),
        option "time_zone" zone, option "input_filename" (text "<stdin>"),
        option "on_debug" (.atom "nil"), option "on_stderr" (.atom "nil")]) := by cbv
  unfold «stream_defaults_take_the_supplied_ambient_zone:ensures/1»
  rw [normalized, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

theorem explicit_stream_overrides (ambient zone nullInput onError : Term) :
    «stream_explicit_zone_and_modes_override_defaults:ensures/4» ambient zone nullInput onError = .ok Term.true := by
  have normalized :
      «stream_options!/2» (Term.list [option "time_zone" zone, option "null_input" nullInput,
        option "on_error" onError]) ambient =
      .ok (Term.list [option "on_stderr" (.atom "nil"), option "on_debug" (.atom "nil"),
        option "input_filename" (text "<stdin>"), option "time_zone" zone,
        option "null_input" nullInput, option "on_error" onError]) := by cbv
  unfold «stream_explicit_zone_and_modes_override_defaults:ensures/4»
  change («stream_options!/2» (Term.list [option "time_zone" zone, option "null_input" nullInput,
    option "on_error" onError]) ambient >>= _) = _
  rw [normalized, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

theorem all_compile_overrides (paths source named positional env imports : Term) :
    «compiler_preserves_all_explicit_options:ensures/6» paths source named positional env imports =
      .ok Term.true := by
  let options := Term.list [option "source_name" source, option "arguments" positional,
    option "module_paths" paths, option "bindings" named, option "env" env, option "allow_imports" imports]
  have normalized : «compile_options!/1» options = .ok options := by cbv
  change («compile_options!/1» options >>= fun result => «=:=/2» result options) = _
  rw [normalized, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

theorem all_stream_overrides (zone input onError nullInput debug stderr : Term) :
    «stream_preserves_all_explicit_options:ensures/6» zone input onError nullInput debug stderr =
      .ok Term.true := by
  let options := Term.list [option "on_stderr" stderr, option "input_filename" input,
    option "on_debug" debug, option "null_input" nullInput, option "time_zone" zone,
    option "on_error" onError]
  have normalized : «stream_options!/2» options (.atom "ambient_zone") = .ok options := by cbv
  change («stream_options!/2» options (.atom "ambient_zone") >>= fun result =>
    «=:=/2» result options) = _
  rw [normalized, Lynx.Except.ok_bind]
  exact «=:=/2_self» _

end Elixir.BeamJQ.OptionLawsTest
