defmodule BeamJQ.TimeFieldLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Time

  @compile {:no_warn_undefined, {Time, :integer_field, 1}}

  laws "calendar field truncation and saturation" do
    postlude("time_field_laws")

    law(calendar_fields_truncate_then_saturate(value),
      requires: is_integer(value) or is_float(value),
      expects: Time.integer_field(value) === clamp(trunc(value)),
      proof: ~LEAN"exact field_clamp_law value requires"
    )

    law(infinite_calendar_fields_saturate_to_the_signed_endpoints(),
      expects:
        {Time.integer_field(:negative_infinity), Time.integer_field(:positive_infinity)} ===
          {-2_147_483_648, 2_147_483_647},
      proof: ~LEAN"rfl"
    )
  end

  defp clamp(value) when value < -2_147_483_648, do: -2_147_483_648
  defp clamp(value) when value > 2_147_483_647, do: 2_147_483_647
  defp clamp(value), do: value
end
