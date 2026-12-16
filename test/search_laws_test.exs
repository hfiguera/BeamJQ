defmodule BeamJQ.SearchLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Search

  laws "generator search" do
    postlude("search_laws")
    termination_suffix(&Search.last_result/4, ~LEAN"partial_fixpoint")
    termination_suffix(&Search.nth_result/4, ~LEAN"partial_fixpoint")

    law(first_keeps_the_observed_event_and_unread_state(event, rest),
      ensures: Search.first(&next_event/1, [event | rest]) === {[event], rest},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => first_event_law depth event rest⟩
      """
    )

    law(first_emits_nothing_for_an_empty_generator(state),
      ensures: Search.first(&halt/1, state) === {:halt, state},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => first_empty_law depth state⟩
      """
    )

    law(nth_selects_after_two_values(first, second, selected, rest),
      ensures:
        Search.nth(
          &next_event/1,
          [{:value, first}, {:value, second}, {:value, selected} | rest],
          2,
          &step_count/1
        ) === {[{:value, selected}], rest},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => nth_two_law depth first second selected rest⟩
      """
    )

    law(nth_preserves_generator_error(error, rest, index),
      ensures:
        Search.nth(&next_event/1, [{:error, error} | rest], index, &step_count/1) ===
          {[{:error, error}], rest},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => nth_generator_error_law depth error rest index⟩
      """
    )

    law(last_has_no_value_for_an_empty_generator(path),
      ensures: elem(Search.last(&halt/1, %{path: path}, path), 0) === :halt,
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => last_empty_law depth path⟩
      """
    )

    law(last_propagates_failure(error),
      ensures: Search.last(&fail/1, error, nil) === {[{:error, error}], error},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => last_propagates_failure_law depth error⟩
      """
    )
  end

  defp next_event([]), do: {:halt, []}
  defp next_event([event | rest]), do: {[event], rest}
  defp step_count(0), do: :select
  defp step_count(index), do: {:continue, index - 1}
  defp halt(state), do: {:halt, state}
  defp fail(error), do: {[{:error, error}], error}
end
