defmodule BeamJQ.StringContainmentLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Comparison, Containment, Object, RuntimeError}
  alias BeamJQ.Evaluator.Matching

  laws "literal string containment" do
    postlude("string_containment_laws")

    # The proof stays on the binary branch.
    cutoff(&RuntimeError.from_value/1)
    cutoff(&RuntimeError.invalid_containment/2)
    cutoff(&Matching.contains_items/4)
    cutoff(&Matching.contains_fields/4)
    cutoff(&Object.entries/1)
    cutoff(&Comparison.equal_bounded/2)

    law(string_containment_matches_bytes(),
      ensures:
        {Containment.check("éaé", "aé"), Containment.check("éaé", "éé"),
         Containment.check("éaé", "")} === {{:ok, true}, {:ok, false}, {:ok, true}},
      proof: ~LEAN"exact string_containment_law"
    )
  end
end
