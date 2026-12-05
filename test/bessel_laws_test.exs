defmodule BeamJQ.BesselLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Bessel

  @compile {:no_warn_undefined, [{Bessel, :jn, 2}, {Bessel, :yn, 2}]}

  laws "Bessel zero and infinity endpoints" do
    postlude("bessel_laws")
    cutoff(&Bessel.leading_term/2)
    cutoff(&Bessel.base/3)
    cutoff(&Bessel.climb/6)
    cutoff(&Bessel.backward/2)

    law(zero_endpoints_for_integer_orders(order),
      requires: is_integer(order),
      expects:
        {Bessel.jn(order, 0.0), Bessel.yn(order, 0.0)} ===
          {if(order === 0, do: 1.0, else: 0.0), :negative_infinity},
      proof: ~LEAN"exact zero_endpoints_law order requires"
    )

    law(positive_infinity_has_zero_endpoints(order),
      expects:
        {Bessel.jn(order, :positive_infinity), Bessel.yn(order, :positive_infinity)} ===
          {0.0, 0.0},
      proof: ~LEAN"rfl"
    )
  end
end
