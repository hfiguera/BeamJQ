defmodule BeamJQ.Verification.S03LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "interpolation frames preserve the original input for the prefix" do
    law(verified_s03(prefix, expression, formatter, completed, original, rest),
      expects:
        case BeamJQ.Compiler.interpolate_string(prefix, expression, formatter) do
          {:binary, operator, left, right} ->
            frame = BeamJQ.Evaluator.Core.binary_right_frame(operator, left, original)

            {right, frame,
             BeamJQ.Evaluator.Core.binary_left_step(operator, left, completed, original, rest)} ===
              {{:pipe, expression, {:format, formatter}},
               {:right_operand, :add, prefix, original},
               {prefix, original, [{:left_operand, :add, completed} | rest]}}
        end,
      proof: ~LEAN"""
      simp [«verified_s03:ensures/6», Elixir.BeamJQ.Compiler.«interpolate_string/3», Elixir.BeamJQ.Evaluator.Core.«binary_right_frame/3», Elixir.BeamJQ.Evaluator.Core.«binary_left_step/5», Erlang.erlang.«=:=/2»]
      """
    )
  end
end
