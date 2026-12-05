defmodule BeamJQ.InputEffectLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Core

  laws "input metadata and reporting transitions" do
    law(metadata_before_the_first_read(filename, values),
      expects:
        Core.input_metadata(:input_filename, filename, 0, {:unopened, values}) === nil and
          Core.input_metadata(:input_line_number, filename, 0, {:unopened, values}) ===
            {:number, 0},
      proof: ~LEAN"rfl"
    )

    law(metadata_after_an_attempted_read(filename, count, next),
      expects:
        {Core.input_metadata(:input_filename, filename, count, :done),
         Core.input_metadata(:input_filename, filename, count, {:suspended, next}),
         Core.input_metadata(:input_line_number, filename, count, :done),
         Core.input_metadata(:input_line_number, filename, count, {:suspended, next})} ===
          {filename, filename, {:number, count}, {:number, count}},
      proof: ~LEAN"""
      simp [«metadata_after_an_attempted_read:ensures/3», Elixir.BeamJQ.Evaluator.Core.«input_metadata/4»,
        Erlang.erlang.«=:=/2»]
      """
    )

    law(reporting_without_a_callback_emits_the_input(value),
      expects:
        Core.report_action(nil, value) === {:emit, value} and
          Core.report_action(false, value) === {:emit, value},
      proof: ~LEAN"""
      simp [«reporting_without_a_callback_emits_the_input:ensures/1»,
        Elixir.BeamJQ.Evaluator.Core.«report_action/2», Elixir.BeamJQ.Evaluator.Core.«truthy?/1»,
        Lynx.Except.andAlso, Erlang.erlang.«=:=/2»]
      """
    )

    law(reporting_passes_the_input_to_the_configured_callback(callback, value),
      requires: Core.truthy?(callback),
      expects: Core.report_action(callback, value) === {:report, callback, value},
      proof: ~LEAN"""
      unfold «reporting_passes_the_input_to_the_configured_callback:requires/2» at requires
      simp [«reporting_passes_the_input_to_the_configured_callback:ensures/2»,
        Elixir.BeamJQ.Evaluator.Core.«report_action/2», requires, Erlang.erlang.«=:=/2»]
      """
    )
  end
end
