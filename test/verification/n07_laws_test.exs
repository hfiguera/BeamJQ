defmodule BeamJQ.Verification.N07LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @compile {:no_warn_undefined, {BeamJQ.Path, :validate_path, 1}}
  laws "path container validation" do
    law(path_validation_preserves_selectors_and_reports_wrong_shape(a, b),
      expects:
        case {BeamJQ.Path.validate_path({:array, [a, b]}), BeamJQ.Path.validate_path([a, b]),
              BeamJQ.Path.validate_path(:bad)} do
          {{:ok, tagged}, {:ok, raw}, {:error, %BeamJQ.RuntimeError{message: message}}} ->
            {tagged, raw, message} === {[a, b], [a, b], "Path must be specified as an array"}
        end,
      proof: ~LEAN"""
      have allowed : (compare (2 : Int) 10000).isLE = true := by decide
      simp [«path_validation_preserves_selectors_and_reports_wrong_shape:ensures/2», Elixir.BeamJQ.Path.«validate_path/1», Elixir.BeamJQ.Path.«validate_depth/1», Elixir.BeamJQ.Path.«items/1», Elixir.BeamJQ.Path.«error/1», Erlang.erlang.«=:=/2», Erlang.erlang.«length/1», Erlang.erlang.«=</2», Erlang.erlang.«is_list/1», Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_size/1», Erlang.erlang.«element/2», Erlang.erlang.«==/2», Lynx.Except.andAlso, Lynx.Except.orElse, Lynx.Term.getMapKeys, allowed]
      all_goals exact Lynx.Term.compareExact_self _
      """
    )
  end
end
