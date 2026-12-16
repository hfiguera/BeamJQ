defmodule BeamJQ.Evaluator.PublicArray do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  alias BeamJQ.Evaluator.{ArrayUpdate, Projection}
  alias BeamJQ.Path

  # At the public boundary the source records are already Elixir maps.
  # Only the assigned value needs conversion. Never use this inside a
  # pipeline, where a later filter can observe jq insertion order.
  def prepare({:array, {:pipe, source, body}} = filter, convert),
    do: plan(filter, source, body, :map, convert)

  def prepare(
        {:assignment, :update, {:access, key}, {:array, {:pipe, :iterate, body}}} = filter,
        convert
      ),
      do: plan(filter, {:pipe, {:access, key}, :iterate}, body, :replace, convert)

  def prepare({:assignment, kind, {:pipe, source, {:access, key}}, rhs} = filter, convert),
    do: plan(filter, source, {:assignment, kind, {:access, key}, rhs}, :edit, convert)

  def prepare({:assignment, :update, source, body} = filter, convert),
    do: plan(filter, source, body, :edit, convert)

  def prepare(filter, _convert), do: filter

  defp plan(filter, source, {:assignment, kind, {:access, key}, rhs}, mode, convert)
       when is_binary(key) do
    case Projection.field_edit(kind, rhs) do
      :fallback -> filter
      edit -> {:public_array, {source, mode, &update(&1, key, edit, convert)}, filter}
    end
  end

  defp plan(filter, source, body, mode, convert) do
    case Projection.public_object(body, mode, convert) do
      :fallback -> filter
      project -> {:public_array, {source, mode, project}, filter}
    end
  end

  defverified update(item, key, edit, convert) do
    with {:ok, old} <- Path.access(item, key),
         {:ok, value} <- edit.(old) do
      {:ok, Map.put(item || %{}, key, convert.(value))}
    end
  end

  def run({source, mode, project}, input) do
    # Decide eligibility before the first edit. In particular, iterating an
    # object and updating an array have different result shapes.
    with {:array, items, prefix, []} <- ArrayUpdate.plan(source, input),
         {:ok, {:array, results}} <- collect(mode, items, project) do
      case {mode, prefix} do
        {:map, _} -> {:ok, results}
        {_, []} -> {:ok, results}
        {_, [key]} -> {:ok, Map.put(input, key, results)}
      end
    else
      {:error, _} = error -> error
      _ -> :fallback
    end
  end

  # Assignment targets need the same checked indices as all other writes.
  defp collect(:edit, items, project), do: ArrayUpdate.project(items, project)
  defp collect(_mode, items, project), do: Projection.map(items, project)
end
