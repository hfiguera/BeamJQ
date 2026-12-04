defmodule BeamJQ.Evaluator.Bindings do
  @moduledoc false

  def source_continuation(slot, body, current, continuation) do
    [{:binding_result, slot, body, current, :ordinary} | continuation]
  end

  def store(variables, slot, value, origin), do: Map.put(variables, slot, {value, origin})
  def fetch(variables, slot), do: Map.fetch!(variables, slot)

  # An existing tail restoration already points to the caller's scope.
  def restore_scope([{:restore_scope, _} | _] = pipeline, _scope), do: pipeline
  def restore_scope(pipeline, scope), do: [{:restore_scope, scope} | pipeline]
end
