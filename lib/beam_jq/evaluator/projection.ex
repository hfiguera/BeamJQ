defmodule BeamJQ.Evaluator.Projection do
  @moduledoc false

  alias BeamJQ.Evaluator.Assignment
  alias BeamJQ.{Operators, Path}

  # Prepare once, before visiting any items. Only accept filters that always
  # return one value or an error without observing the input cursor or scope.
  def prepare(:identity), do: &{:ok, &1}
  def prepare({:literal, value}), do: fn _ -> {:ok, value} end
  def prepare({:access, key}) when is_binary(key), do: &Path.access(&1, key)

  def prepare({:binary, operator, :identity, {:literal, right}}),
    do: &Operators.binary(operator, &1, right)

  def prepare({:assignment, :update, {:access, key}, filter}) when is_binary(key),
    do: field(prepare(filter), key)

  def prepare({:assignment, :assign, {:access, key}, {:literal, _} = filter})
      when is_binary(key),
      do: field(prepare(filter), key)

  def prepare({:assignment, {:compound, op}, {:access, key}, {:literal, value}})
      when is_binary(key),
      do: field(prepare(Assignment.compound_update(op, value)), key)

  def prepare(_filter), do: :fallback

  def edit({:assign, value}, suffix), do: at_path(prepare({:literal, value}), suffix)
  def edit({:update, filter, _}, suffix), do: at_path(prepare(filter), suffix)

  defp at_path(project, []), do: project
  defp at_path(project, [key]), do: field(project, key)

  defp field(:fallback, _key), do: :fallback
  defp field(project, key), do: &Path.update_field(&1, key, project)

  def map({:array, items}, project), do: map(items, project)
  def map(items, project), do: collect(items, project, [])

  defp collect([], _project, reversed), do: {:ok, {:array, :lists.reverse(reversed, [])}}

  defp collect([item | rest], project, reversed) do
    case project.(item) do
      {:ok, value} -> collect(rest, project, [value | reversed])
      {:error, _} = error -> error
    end
  end
end
