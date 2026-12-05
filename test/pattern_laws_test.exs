defmodule BeamJQ.PatternLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Pattern

  @compile {:no_warn_undefined, {Pattern, :capture, 2}}

  laws "pattern capture lookup" do
    postlude("pattern_laws")

    law(capture_projects_the_requested_binding(captured, name),
      requires: is_map(captured),
      expects:
        Pattern.capture(captured, name) ===
          case :maps.find(name, captured) do
            {:ok, slot} -> {:variable, slot}
            :error -> {:literal, nil}
          end,
      proof: ~LEAN"exact capture_lookup_law captured name requires"
    )
  end
end
