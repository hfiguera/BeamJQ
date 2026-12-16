defmodule BeamJQ.GammaLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Gamma

  laws "gamma poles at signed zero", options: [maxRecDepth: 8192] do
    law(zero_pole_preserves_the_sign_of_either_binary64_zero(),
      ensures:
        {Gamma.zero_pole(-0.0), Gamma.zero_pole(0.0)} ===
          {:negative_infinity, :positive_infinity},
      proof: ~LEAN"cbv"
    )
  end
end
