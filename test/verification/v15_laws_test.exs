defmodule BeamJQ.Verification.V15LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @compile {:no_warn_undefined, {BeamJQ.Numeric, :extreme, 3}}
  laws "floating extrema skip NaN on either side" do
    cutoff(&BeamJQ.Numeric.less?/2)

    law(verified_v15(value),
      expects:
        {BeamJQ.Numeric.extreme(:nan, value, :min), BeamJQ.Numeric.extreme(value, :nan, :max)} ===
          {value, value},
      proof: ~LEAN"""
      cases value <;> simp [«verified_v15:ensures/1», Elixir.BeamJQ.Numeric.«extreme/3», Erlang.erlang.«=:=/2»]
      split <;> simp_all
      """
    )
  end
end
