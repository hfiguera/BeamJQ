defmodule BeamJQ.Verification.E10LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @compile {:no_warn_undefined, {BeamJQ.Evaluator.Bindings, :bind_arguments, 4}}
  laws "multi-argument caller capture" do
    termination_suffix(&BeamJQ.Evaluator.Bindings.bind_arguments/4, ~LEAN"partial_fixpoint")

    law(two_arguments_capture_the_same_caller(a, b, caller, definition),
      expects:
        case BeamJQ.Evaluator.Bindings.bind_arguments(
               [:a, :b],
               [a, b],
               %{self: definition},
               caller
             ) do
          %{a: one, b: two, self: retained} ->
            {one, two, retained} === {{:argument, a, caller}, {:argument, b, caller}, definition}
        end,
      proof: ~LEAN"""
      simp [«two_arguments_capture_the_same_caller:ensures/4», Elixir.BeamJQ.Evaluator.Bindings.«bind_arguments/4».eq_def, Erlang.maps.«put/3», Lynx.Term.getMapKeys, Erlang.erlang.«=:=/2»]
      """
    )
  end
end
