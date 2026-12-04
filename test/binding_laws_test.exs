defmodule BeamJQ.BindingLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Bindings

  laws "resolved variable bindings" do
    postlude("binding_laws")

    law(
      definition_keeps_body_variables_and_captures_caller(
        id,
        slot,
        closure,
        filter,
        caller,
        variables
      ),
      expects:
        case Bindings.definition_scope(
               %{functions: %{}, variables: variables},
               id,
               closure,
               [slot],
               [filter],
               caller
             ) do
          %{functions: functions, variables: body_variables} ->
            functions === Map.put(%{id => closure}, slot, {:argument, filter, caller}) and
              body_variables === variables
        end,
      proof: ~LEAN"exact definition_scope_law _ _ _ _ _ _"
    )

    law(pattern_retry_keeps_the_original_item(item, matcher, following, rest, slots, next),
      expects:
        Bindings.pattern_attempt(item, [matcher, following | rest], slots, next) ===
          {:try, {:pattern_match, matcher, slots, next},
           {:pattern_fallback, item, {[following | rest], slots}, next}},
      proof: ~LEAN"exact pattern_retry_law _ _ _ _ _ _"
    )

    law(reads_bound_value(variables, slot, value, origin),
      requires: is_map(variables),
      expects:
        Bindings.fetch(Bindings.store(variables, slot, value, origin), slot) === {value, origin},
      proof: ~LEAN"""
      exact reads_bound_value_law variables slot value origin requires
      """
    )

    law(tail_binding_restores_original_scope(pipeline, outer, inner),
      expects:
        Bindings.restore_scope(Bindings.restore_scope(pipeline, outer), inner) ===
          Bindings.restore_scope(pipeline, outer),
      proof: ~LEAN"""
      exact tail_binding_restores_original_scope_law _ _ _
      """
    )

    law(binding_body_keeps_current_input(slot, body, current, pipeline),
      expects:
        Bindings.source_continuation(slot, body, current, pipeline) ===
          [{:binding_result, slot, body, current, :ordinary} | pipeline],
      proof: ~LEAN"""
      exact binding_body_keeps_current_input_law _ _ _ _
      """
    )
  end
end
