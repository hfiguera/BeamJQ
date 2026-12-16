defmodule BeamJQ.GammaLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Gamma

  laws "gamma poles at signed zero", options: [maxRecDepth: 8192] do
    law(zero_pole_preserves_the_sign_of_either_binary64_zero(negative),
      requires: is_boolean(negative),
      ensures:
        Gamma.zero_pole(if(negative, do: -0.0, else: 0.0)) ===
          if(negative, do: :negative_infinity, else: :positive_infinity),
      proof: ~LEAN"""
      have choices : negative = Lynx.Term.true ∨ negative = Lynx.Term.false := by
        unfold «zero_pole_preserves_the_sign_of_either_binary64_zero:requires/1» Erlang.erlang.«is_boolean/1» at requires
        split at requires <;> simp_all [Lynx.Term.true, Lynx.Term.false]
      rcases choices with rfl | rfl <;> cbv
      """
    )
  end
end
