defmodule BeamJQ.Verification.C11LawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @compile {:no_warn_undefined, {BeamJQ.Containment, :nested_contains, 3}}
  laws "containment depth takes precedence over missing fields" do
    cutoff(&BeamJQ.Containment.kind/1)
    cutoff(&BeamJQ.Containment.contains/4)

    law(depth_limit_precedes_missing_field_check(subject, pattern),
      expects:
        {BeamJQ.Containment.nested_contains(subject, pattern, 10_001),
         BeamJQ.Containment.nested_contains(:missing, pattern, 0),
         BeamJQ.Containment.nested_contains(:missing, pattern, 10_001)} ===
          {:too_deep, false, :too_deep},
      proof: ~LEAN"""
      have beyond : compare (10001 : Int) 10000 = .gt := by decide
      have within : compare (0 : Int) 10000 ≠ .gt := by decide
      simp [«depth_limit_precedes_missing_field_check:ensures/2», Elixir.BeamJQ.Containment.«nested_contains/3», Erlang.erlang.«>/2», Erlang.erlang.«=:=/2», beyond, within]
      """
    )
  end
end
