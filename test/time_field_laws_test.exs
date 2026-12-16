defmodule BeamJQ.TimeFieldLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Time

  laws "calendar field truncation and saturation" do
    postlude("time_field_laws")

    law(calendar_fields_truncate_then_saturate(value),
      requires: is_integer(value) or is_float(value),
      ensures: Time.integer_field(value) === clamp(trunc(value)),
      proof: ~LEAN"exact field_clamp_law value requires"
    )

    law(infinite_calendar_fields_saturate_to_the_signed_endpoints(infinity),
      requires: infinity in [:negative_infinity, :positive_infinity],
      ensures:
        Time.integer_field(infinity) ===
          if(infinity == :negative_infinity, do: -2_147_483_648, else: 2_147_483_647),
      proof: ~LEAN"""
      have choices : infinity = .atom "negative_infinity" ∨ infinity = .atom "positive_infinity" := by
        simp [«infinite_calendar_fields_saturate_to_the_signed_endpoints:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl <;> cbv
      """
    )
  end

  defp clamp(value) when value < -2_147_483_648, do: -2_147_483_648
  defp clamp(value) when value > 2_147_483_647, do: 2_147_483_647
  defp clamp(value), do: value
end
