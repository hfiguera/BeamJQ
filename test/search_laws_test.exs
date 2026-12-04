defmodule BeamJQ.SearchLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Search

  laws "generator search" do
    postlude("search_laws")
    termination_suffix(&Search.last_result/4, ~LEAN"partial_fixpoint")

    law(first_keeps_the_observed_event_and_unread_state(event, rest),
      expects: Search.first(&next_event/1, [event | rest]) === {[event], rest},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => first_event_law depth event rest⟩
      """
    )

    law(first_emits_nothing_for_an_empty_generator(state),
      expects: Search.first(&halt/1, state) === {:halt, state},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => first_empty_law depth state⟩
      """
    )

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

  defp next_event([event | rest]), do: {[event], rest}
  defp halt(state), do: {:halt, state}
  defp fail(error), do: {[{:error, error}], error}
end
