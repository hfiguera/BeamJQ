defmodule BeamJQ.BindingLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Bindings

  laws "resolved variable bindings" do
    postlude("binding_laws")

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
