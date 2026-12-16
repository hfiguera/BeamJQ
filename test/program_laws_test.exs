defmodule BeamJQ.ProgramLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Core
  alias BeamJQ.Program

  laws "compiled program representation and core dispatch" do
    law(successful_resolution_stores_the_exact_filter(filter),
      ensures: Program.from_resolution({:ok, filter}) === {:ok, %Program{filter: filter}},
      proof: ~LEAN"""
      simp [«successful_resolution_stores_the_exact_filter:ensures/1»,
        Elixir.BeamJQ.Program.«from_resolution/1», Erlang.erlang.«=:=/2»]
      """
    )

    law(evaluator_filter_extraction_round_trips_resolution(filter),
      ensures:
        case Program.from_resolution({:ok, filter}) do
          {:ok, program} -> Program.filter(program) === filter
        end,
      proof: ~LEAN"""
      simp [«evaluator_filter_extraction_round_trips_resolution:ensures/1»,
        Elixir.BeamJQ.Program.«from_resolution/1», Elixir.BeamJQ.Program.«filter/1»,
        Lynx.Term.getMapKeys, Erlang.erlang.«=:=/2»]
      """
    )

    law(failed_resolution_preserves_its_error(reason),
      ensures: Program.from_resolution({:error, reason}) === {:error, reason},
      proof: ~LEAN"""
      simp [«failed_resolution_preserves_its_error:ensures/1»,
        Elixir.BeamJQ.Program.«from_resolution/1», Erlang.erlang.«=:=/2»]
      """
    )

    law(
      packaged_core_filters_produce_their_resolved_transitions(
        value,
        current,
        pipeline,
        pending,
        context
      ),
      ensures:
        {resolved_step(:identity, current, pipeline, pending, context),
         resolved_step(:empty, current, pipeline, pending, context),
         resolved_step({:literal, value}, current, pipeline, pending, context)} ===
          {{:emit, current}, :advance, {:emit_changed, value}},
      proof: ~LEAN"""
      simp [«packaged_core_filters_produce_their_resolved_transitions:ensures/5»,
        «resolved_step/5», Elixir.BeamJQ.Program.«from_resolution/1»,
        Elixir.BeamJQ.Program.«filter/1», Elixir.BeamJQ.Evaluator.Core.«step/5»,
        Lynx.Term.getMapKeys, Erlang.erlang.«=:=/2»]
      """
    )
  end

  defp resolved_step(filter, current, pipeline, pending, context) do
    {:ok, program} = Program.from_resolution({:ok, filter})
    Core.step(Program.filter(program), current, pipeline, pending, context)
  end
end
