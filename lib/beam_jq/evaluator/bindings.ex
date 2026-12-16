defmodule BeamJQ.Evaluator.Bindings do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  def source_continuation(slot, body, current, continuation) do
    [{:binding_result, slot, body, current, :ordinary} | continuation]
  end

  def store(variables, slot, value, origin), do: Map.put(variables, slot, {value, origin})
  def fetch(variables, slot), do: Map.fetch!(variables, slot)

  def definition_scope(%{functions: functions} = scope, id, closure, params, arguments, caller) do
    functions = bind_arguments(params, arguments, Map.put(functions, id, closure), caller)
    %{scope | functions: functions}
  end

  defverified bind_arguments([slot | params], [filter | arguments], functions, caller) do
    bind_arguments(
      params,
      arguments,
      Map.put(functions, slot, {:argument, filter, caller}),
      caller
    )
  end

  defverified bind_arguments(_params, _arguments, functions, _caller), do: functions

  def pattern_attempt(item, [matcher, following | rest], slots, next) do
    {:try, {:pattern_match, matcher, slots, next},
     {:pattern_fallback, item, {[following | rest], slots}, next}}
  end

  def pattern_attempt(_item, [matcher], slots, next),
    do: {:pattern_match, matcher, slots, next}

  # An existing tail restoration already points to the caller's scope.
  def restore_scope([{:restore_scope, _} | _] = pipeline, _scope), do: pipeline
  def restore_scope(pipeline, scope), do: [{:restore_scope, scope} | pipeline]
end
