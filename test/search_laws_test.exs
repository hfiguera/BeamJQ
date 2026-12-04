defmodule BeamJQ.SearchLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Search

  laws "last generator result" do
    postlude("search_laws")
    termination_suffix(&Search.last_result/4, ~LEAN"partial_fixpoint")

    law(last_has_no_value_for_an_empty_generator(path),
      expects: elem(Search.last(&halt/1, %{path: path}, path), 0) === :halt,
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => last_empty_law depth path⟩
      """
    )

    law(last_propagates_failure(error),
      expects: Search.last(&fail/1, error, nil) === {[{:error, error}], error},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => last_propagates_failure_law depth error⟩
      """
    )
  end

  defp halt(state), do: {:halt, state}
  defp fail(error), do: {[{:error, error}], error}
end
