defmodule BeamJQ.ObjectTransformLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{ArrayDifference, Comparison, JSON, Object, Operators, RuntimeError, Value}
  alias BeamJQ.Evaluator.Entries

  laws "object entries and merge" do
    postlude("object_transform_laws")

    # Exclude unrelated operator branches and the generic Enumerable protocol.
    # The list path through Enum.reduce/3 and both object operations stay live.
    cutoff(&RuntimeError.invalid_keys/1)
    cutoff(&RuntimeError.invalid_arithmetic/3)
    cutoff(&JSON.encode/1)
    cutoff(&ArrayDifference.run/2)
    cutoff(&BeamJQ.Number.binary/3)
    cutoff(&Operators.repeat/2)
    cutoff(&Comparison.equal_bounded/2)
    cutoff(&Comparison.compare_bounded/2)
    cutoff(&Value.split/2)
    cutoff(&Enumerable.reduce/3)
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    termination_suffix(&Entries.enumerate/4, ~LEAN"partial_fixpoint")

    law(public_entry(value),
      ensures: Entries.public(%{"k" => value}) === {:ok, [%{"key" => "k", "value" => value}]},
      proof: ~LEAN"exact public_law value"
    )

    law(ordered_entry(value),
      ensures:
        Entries.run(%Object{fields: %{"k" => value}, reverse_keys: ["k"]}) ===
          {:ok, {:array, [Entries.entry("k", value)]}},
      proof: ~LEAN"exact ordered_law value"
    )

    law(shallow_replaces_object(value),
      ensures:
        Operators.binary(:add, %{"k" => %{"a" => nil}}, %{"k" => value}) ===
          {:ok, %Object{fields: %{"k" => value}, reverse_keys: ["k"]}},
      proof: ~LEAN"exact shallow_law value"
    )

    law(recursive_preserves_child(value),
      requires: is_integer(value),
      ensures:
        Operators.binary(:multiply, %{"k" => %{"a" => value}}, %{"k" => %{}}) ===
          {:ok,
           %Object{
             fields: %{"k" => %Object{fields: %{"a" => value}, reverse_keys: ["a"]}},
             reverse_keys: ["k"]
           }},
      proof: ~LEAN"exact recursive_law value requires"
    )
  end
end
