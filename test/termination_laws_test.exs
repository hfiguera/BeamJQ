defmodule BeamJQ.TerminationLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Core
  alias BeamJQ.{Resolver, RuntimeError}

  laws "label lowering and terminal errors" do
    law(label_catches_only_its_own_binding(name, body),
      ensures:
        Resolver.label_filter(name, body) ===
          {:bind, {:label, name}, :new_label,
           {:try, body,
            {:conditional, {:binary, :eq, :identity, {:variable, {:label, name}}}, :empty,
             {:invoke, "error", []}}}},
      proof: ~LEAN"""
      simp [«label_catches_only_its_own_binding:ensures/2», Elixir.BeamJQ.Resolver.«label_filter/2»,
        Erlang.erlang.«=:=/2»]
      """
    )

    law(break_raises_the_bound_label(name),
      ensures:
        Resolver.break_filter(name) ===
          {:pipe, {:variable, {:label, name}}, {:invoke, "error", []}},
      proof: ~LEAN"""
      simp [«break_raises_the_bound_label:ensures/1», Elixir.BeamJQ.Resolver.«break_filter/1»,
        Erlang.erlang.«=:=/2»]
      """
    )

    law(halt_error_cuts_off_pending_work(status, message, payload, source, pending, scope),
      ensures:
        case Core.stop_with_error(
               %RuntimeError{message: message, payload: {:value, payload}},
               status,
               %{source: source, pending: pending, scope: scope}
             ) do
          {[
             {:halt_error,
              %RuntimeError{message: actual, payload: {:value, value}, exit_status: code}}
           ], %{source: {:stopped, remaining}, pending: [], scope: saved}} ->
            {actual, value, code, remaining, saved} === {message, payload, status, source, scope}
        end,
      proof: ~LEAN"""
      simp [«halt_error_cuts_off_pending_work:ensures/6», Elixir.BeamJQ.Evaluator.Core.«stop_with_error/3»,
        Elixir.BeamJQ.Evaluator.Core.«stop/2», Erlang.erlang.«=:=/2», Lynx.Term.getMapKeys, Lynx.Term.mapLookup, Lynx.Term.mapPut,
        Erlang.erlang.«is_map/1», Erlang.maps.«update/3»]
      """
    )
  end
end
