defmodule BeamJQ.Verification.V15LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @compile {:no_warn_undefined, {BeamJQ.Numeric, :extreme, 3}}
  laws "floating extrema skip NaN on either side" do
    cutoff(&BeamJQ.Numeric.less?/2)

    law(floating_extrema_choose_the_non_nan_operand(value),
      expects:
        {BeamJQ.Numeric.extreme(:nan, value, :min), BeamJQ.Numeric.extreme(value, :nan, :max)} ===
          {value, value},
      proof: ~LEAN"""
      cases value <;> simp [«floating_extrema_choose_the_non_nan_operand:ensures/1», Elixir.BeamJQ.Numeric.«extreme/3», Erlang.erlang.«=:=/2»]
      split <;> simp_all
      """
    )
  end
end
