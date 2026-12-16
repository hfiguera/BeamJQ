defmodule BeamJQ.OptionLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Options

  laws "public compile and stream option defaults" do
    postlude("beam_jq_option_laws")
    cutoff(&Keyword.validate!/2)
    cutoff(&Kernel.inspect/2)
    cutoff(&ArgumentError.exception/1)
    termination_suffix(&Keyword.validate/5, ~LEAN"partial_fixpoint")
    termination_suffix(&Keyword.find_key!/3, ~LEAN"partial_fixpoint")
    termination_suffix(&Keyword.move_pairs!/2, ~LEAN"partial_fixpoint")

    law(implicit_and_explicit_compiler_defaults_agree(explicit),
      requires: is_boolean(explicit),
      ensures:
        Options.compile_options!(if(explicit, do: [env: :system, allow_imports: true], else: [])) ===
          [
            module_paths: [],
            source_name: "<top-level>",
            bindings: %{},
            arguments: [],
            env: :system,
            allow_imports: true
          ],
      proof: ~LEAN"""
      have choices : explicit = Lynx.Term.true ∨ explicit = Lynx.Term.false := by
        unfold «implicit_and_explicit_compiler_defaults_agree:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl <;> cbv
      """
    )

    law(compiler_keeps_explicit_named_and_positional_arguments(named, positional),
      ensures:
        Options.compile_options!(bindings: named, arguments: positional) ===
          [
            allow_imports: true,
            env: :system,
            module_paths: [],
            source_name: "<top-level>",
            bindings: named,
            arguments: positional
          ],
      proof: ~LEAN"exact compiler_argument_overrides named positional"
    )

    law(compiler_keeps_environment_and_import_overrides(env, imports),
      ensures:
        Options.compile_options!(env: env, allow_imports: imports) ===
          [
            module_paths: [],
            source_name: "<top-level>",
            bindings: %{},
            arguments: [],
            env: env,
            allow_imports: imports
          ],
      proof: ~LEAN"""
      exact compiler_environment_overrides env imports
      """
    )

    law(stream_defaults_take_the_supplied_ambient_zone(zone),
      ensures:
        Options.stream_options!([], zone) ===
          [
            null_input: false,
            on_error: :raise,
            time_zone: zone,
            input_filename: "<stdin>",
            on_debug: nil,
            on_stderr: nil
          ],
      proof: ~LEAN"exact ambient_zone_defaults zone"
    )

    law(stream_explicit_zone_and_modes_override_defaults(ambient, zone, null_input, on_error),
      ensures:
        Options.stream_options!(
          [time_zone: zone, null_input: null_input, on_error: on_error],
          ambient
        ) ===
          [
            on_stderr: nil,
            on_debug: nil,
            input_filename: "<stdin>",
            time_zone: zone,
            null_input: null_input,
            on_error: on_error
          ],
      proof: ~LEAN"exact explicit_stream_overrides ambient zone null_input on_error"
    )

    law(compiler_preserves_all_explicit_options(paths, source, named, positional, env, imports),
      ensures:
        Options.compile_options!(
          source_name: source,
          arguments: positional,
          module_paths: paths,
          bindings: named,
          env: env,
          allow_imports: imports
        ) === [
          source_name: source,
          arguments: positional,
          module_paths: paths,
          bindings: named,
          env: env,
          allow_imports: imports
        ],
      proof: ~LEAN"exact all_compile_overrides paths source named positional env imports"
    )

    law(stream_preserves_all_explicit_options(zone, input, on_error, null_input, debug, stderr),
      ensures:
        Options.stream_options!(
          [
            on_stderr: stderr,
            input_filename: input,
            on_debug: debug,
            null_input: null_input,
            time_zone: zone,
            on_error: on_error
          ],
          :ambient_zone
        ) ===
          [
            on_stderr: stderr,
            input_filename: input,
            on_debug: debug,
            null_input: null_input,
            time_zone: zone,
            on_error: on_error
          ],
      proof: ~LEAN"exact all_stream_overrides zone input on_error null_input debug stderr"
    )
  end

  laws "public stream option values" do
    postlude("beam_jq_stream_mode_laws")

    law(invalid_null_input_takes_priority(null_input, on_error),
      requires: not is_boolean(null_input),
      ensures: Options.stream_mode(null_input, on_error) === :invalid_null_input,
      proof: ~LEAN"exact invalid_null_input_law null_input on_error requires"
    )

    law(accepted_modes_preserve_the_boolean_and_error_action(null_input),
      requires: is_boolean(null_input),
      ensures:
        {Options.stream_mode(null_input, :raise), Options.stream_mode(null_input, :emit)} ===
          {{:ok, null_input, :raise}, {:ok, null_input, :emit}},
      proof: ~LEAN"exact accepted_modes_law null_input requires"
    )

    law(other_error_actions_are_rejected(null_input, on_error),
      requires: is_boolean(null_input) and on_error !== :raise and on_error !== :emit,
      ensures: Options.stream_mode(null_input, on_error) === :invalid_on_error,
      proof: ~LEAN"exact invalid_error_mode_law null_input on_error requires"
    )
  end

  laws "keyword layout rejections before diagnostics" do
    cutoff(&Kernel.inspect/2)
    cutoff(&ArgumentError.exception/1)
    termination_suffix(&Keyword.validate/5, ~LEAN"partial_fixpoint")
    termination_suffix(&Keyword.find_key!/3, ~LEAN"partial_fixpoint")
    termination_suffix(&Keyword.move_pairs!/2, ~LEAN"partial_fixpoint")

    law(unknown_and_repeated_keys_are_rejected(first, second),
      ensures:
        {Keyword.validate([unrecognized: first], null_input: false),
         Keyword.validate([null_input: first, null_input: second], null_input: false),
         Keyword.validate([null_input: first], null_input: false)} ===
          {{:error, [:unrecognized]}, {:error, [:null_input]}, {:ok, [null_input: first]}},
      proof: ~LEAN"""
      conv => lhs; unfold «unknown_and_repeated_keys_are_rejected:ensures/2»
      simp [Elixir.Keyword.«validate/2», Elixir.Keyword.«validate/5».eq_def,
        Elixir.Keyword.«find_key!/3».eq_def, Elixir.Keyword.«move_pairs!/2».eq_def,
        Erlang.erlang.«is_list/1», Erlang.erlang.«=:=/2», Lynx.Except.andAlso]
      """
    )
  end
end
