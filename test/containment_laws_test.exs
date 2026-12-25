defmodule BeamJQ.ContainmentLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Comparison, Containment, Decimal, JSON, Number, Resolver, RuntimeError}
  alias BeamJQ.Evaluator.{Bindings, Matching}

  laws "recursive contains and inside", options: [maxRecDepth: 8192, maxHeartbeats: 1_500_000] do
    postlude("containment_laws")
    cutoff(&Enumerable.reduce/3)
    cutoff(&Enum.map_range/4)
    cutoff(&Enum.reduce_range/5)
    cutoff(&Comparison.compare_objects/4)
    cutoff(&Decimal.new/2)
    cutoff(&Decimal.from_float/1)
    termination_suffix(&Decimal.ordering_key/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Decimal.trim_coefficient_zeros/1, ~LEAN"partial_fixpoint")
    cutoff(&:erts_debug.same/2)
    cutoff(&JSON.encode/1)
    cutoff(&RuntimeError.display/1)
    termination_suffix(&Comparison.compare/4, ~LEAN"partial_fixpoint", recur: true)
    termination_suffix(&Number.double/1, ~LEAN"partial_fixpoint")
    termination_suffix(&Matching.contains_items/4, ~LEAN"partial_fixpoint")
    termination_suffix(&Matching.contains_item/4, ~LEAN"partial_fixpoint")
    termination_suffix(&Matching.contains_fields/4, ~LEAN"partial_fixpoint")

    law(depth_precedes_missing_nested_key(n),
      requires: is_integer(n),
      ensures:
        {Containment.nested_contains(%{}, %{"x" => n}, 10_000),
         Containment.nested_contains(%{}, %{"x" => n}, 9_999)} === {:too_deep, false},
      proof: ~LEAN"exact boundary_law n requires"
    )

    law(reuses_nested_matches(n),
      requires: is_integer(n),
      ensures: Containment.check([{:array, [n]}], [[n], [n]]) === {:ok, true},
      proof: ~LEAN"exact reuse_law n requires"
    )

    law(inside_uses_saved_pattern(slot, n),
      requires: is_integer(n),
      ensures:
        inside_result(%{"k" => n}, %{"k" => n, "extra" => nil}, %{}, slot, nil) === {:ok, true},
      proof: ~LEAN"exact inside_law slot n requires"
    )
  end

  # Follow the resolved bind, pipe and saved variable for one emitted container.
  # Container evaluation and stream scheduling are outside this composition.
  defp inside_result(pattern, container, variables, slot, origin) do
    {:bind, save, :identity, {:pipe, {:literal, value}, {:contains, {:variable, read}}}} =
      Resolver.inside_filter({:literal, container}, slot)

    scope = Bindings.store(variables, save, pattern, origin)
    {saved, _origin} = Bindings.fetch(scope, read)
    Containment.check(value, saved)
  end
end
