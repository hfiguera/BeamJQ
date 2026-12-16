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

    law(every_binary_contains_itself_and_the_empty_pattern(subject),
      requires: is_binary(subject),
      ensures:
        Containment.check(subject, subject) === {:ok, true} and
          Containment.check(subject, "") === {:ok, true},
      proof: ~LEAN"exact containment_law subject requires"
    )
  end

  test "containment matches bytes in a multibyte subject" do
    assert {Containment.check("éaé", "aé"), Containment.check("éaé", "éé"),
            Containment.check("éaé", "")} ===
             {{:ok, true}, {:ok, false}, {:ok, true}}
  end
end
