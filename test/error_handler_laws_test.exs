defmodule BeamJQ.ErrorHandlerLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.ErrorHandler
  alias BeamJQ.RuntimeError

  laws "error continuation routing" do
    postlude("error_handler_laws")
    termination_suffix(&ErrorHandler.active_boundary/1, ~LEAN"partial_fixpoint")
    termination_suffix(&ErrorHandler.pending_boundary/2, ~LEAN"partial_fixpoint")

    law(catch_retains_value(payload, message, exit_status),
      expects:
        RuntimeError.catch_value(%RuntimeError{
          message: message,
          payload: {:value, payload},
          exit_status: exit_status
        }) === payload,
      proof: ~LEAN"exact catch_retains_value_law _ _ _"
    )

    law(catch_uses_diagnostic(message, exit_status),
      expects:
        RuntimeError.catch_value(%RuntimeError{message: message, exit_status: exit_status}) ===
          message,
      proof: ~LEAN"exact catch_uses_diagnostic_law _ _"
    )

    law(
      installed_handler_receives_value(id, handler, pipeline, pending, context, payload, message),
      expects:
        case ErrorHandler.install(id, handler, pipeline, pending, context) do
          {active, jobs} ->
            ErrorHandler.route(
              %RuntimeError{message: message, payload: {:value, payload}},
              active,
              jobs
            )
        end === {:caught, handler, payload, pipeline, context, pending},
      proof: ~LEAN"exact installed_handler_receives_value_law _ _ _ _ _ _ _"
    )

    law(installed_handler_restores_context(id, handler, pipeline, pending, context),
      expects:
        case ErrorHandler.install(id, handler, pipeline, pending, context) do
          {active, jobs} -> ErrorHandler.unwind(active, jobs)
        end === {:caught, handler, pipeline, context, pending},
      proof: ~LEAN"exact installed_handler_law _ _ _ _ _"
    )

    law(catches_inner_handler(id, handler, context, outer_id, outer_handler, remaining),
      expects:
        ErrorHandler.unwind(
          [:ordinary, {:handler_boundary, id}, {:handler_boundary, outer_id}],
          [
            :unfinished,
            {{:handler_boundary, id}, handler, context},
            {{:handler_boundary, outer_id}, outer_handler, context} | remaining
          ]
        ) ===
          {:caught, handler, [{:handler_boundary, outer_id}], context,
           [{{:handler_boundary, outer_id}, outer_handler, context} | remaining]},
      proof: ~LEAN"""
      exact catches_inner_handler_law _ _ _ _ _ _
      """
    )

    law(ignores_suspended_handler(id, handler, context, pending),
      expects:
        ErrorHandler.unwind([:ordinary], [{{:handler_boundary, id}, handler, context} | pending]) ===
          :uncaught,
      proof: ~LEAN"""
      exact ignores_suspended_handler_law _ _ _ _
      """
    )
  end
end
