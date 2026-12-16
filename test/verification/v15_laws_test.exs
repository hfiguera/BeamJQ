defmodule BeamJQ.Verification.V15LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "scaled hypotenuse" do
    postlude("../hypot_laws")

    law(hypot_factor_returns_a_float(ratio),
      requires: is_float(ratio) and 1.0 + ratio * ratio >= 0.0,
      ensures: is_float(BeamJQ.Numeric.hypot_factor(ratio)),
      proof: ~LEAN"exact hypot_factor_defined ratio requires"
    )
  end

  laws "floating extrema skip NaN on either side" do
    cutoff(&BeamJQ.Numeric.less?/2)

    law(floating_extrema_choose_the_non_nan_operand(value),
      ensures:
        {BeamJQ.Numeric.extreme(:nan, value, :min), BeamJQ.Numeric.extreme(value, :nan, :max)} ===
          {value, value},
      proof: ~LEAN"""
      cases value <;> simp [«floating_extrema_choose_the_non_nan_operand:ensures/1», Elixir.BeamJQ.Numeric.«extreme/3», Erlang.erlang.«=:=/2»]
      split <;> simp_all
      """
    )
  end
end
