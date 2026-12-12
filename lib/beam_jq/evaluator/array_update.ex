defmodule BeamJQ.Evaluator.ArrayUpdate do
  @moduledoc false

  alias BeamJQ.Path

  # One iteration, optionally under an object field and/or followed by a field,
  # visits disjoint slots in order. Decide eligibility before running any user
  # code: falling back after an edit would replay reads and callbacks.
  def plan({:pipe, target, {:access, key}}, root) when is_binary(key),
    do: locate(target, root, [key])

  def plan(target, root), do: locate(target, root, [])

  defp locate(:iterate, root, suffix), do: array(root, [], suffix)

  defp locate({:pipe, {:access, key}, :iterate}, root, suffix)
       when is_binary(key) and is_map(root) do
    {:ok, value} = Path.access(root, key)
    array(value, [key], suffix)
  end

  defp locate(_target, _root, _suffix), do: :fallback

  defp array({:array, items}, prefix, suffix), do: array(items, prefix, suffix)
  defp array(items, prefix, suffix) when is_list(items), do: {:array, items, prefix, suffix}
  defp array(_other, _prefix, _suffix), do: :fallback

  def run({:array, [], _, _}, root, source, _edit), do: {{:ok, root, []}, source}

  def run({:array, items, prefix, suffix}, root, source, edit) do
    case collect(items, 0, source, [], step(edit, suffix)) do
      {:done, array, source} ->
        {:ok, updated} = Path.set(root, prefix, array)
        {{:ok, updated, []}, source}

      failure ->
        failure
    end
  end

  def project(items, project) do
    case collect(items, 0, nil, [], step(project, [])) do
      {:done, array, nil} -> {:ok, array}
      {error, nil} -> error
    end
  end

  # A prepared edit cannot delete a slot or advance the shared input.
  defp step(project, _suffix) when is_function(project, 1) do
    fn item, index, source ->
      case project.(item) do
        {:ok, updated} -> keep(updated, index, source)
        {:error, _} = error -> {error, source}
      end
    end
  end

  defp step(edit, suffix),
    do: fn item, index, cursor -> slot(edit.(item, suffix, cursor), index) end

  # A missing result removes just this slot or its selected field. The unread
  # tail is the original list, so dropping a slot cannot shift a later target.
  defp slot({{:ok, _item, [[]]}, source}, _index), do: {:drop, source}

  defp slot({{:ok, item, [field]}, source}, _index) do
    {:ok, updated, _} = Path.delete(item, [field])
    {:keep, updated, source}
  end

  defp slot({{:ok, item, []}, source}, index), do: keep(item, index, source)
  defp slot(failure, _index), do: failure

  # Check the destination after the edit so an update error still wins.
  @compile {:inline, keep: 3}
  defp keep(item, index, source) do
    case Path.write_position(index) do
      {:ok, _} -> {:keep, item, source}
      {:error, _} = error -> {error, source}
    end
  end

  def collect([], _index, source, reversed, _step),
    do: {:done, {:array, :lists.reverse(reversed, [])}, source}

  def collect([item | rest], index, source, reversed, step) do
    case step.(item, index, source) do
      {:keep, value, next} -> collect(rest, index + 1, next, [value | reversed], step)
      {:drop, next} -> collect(rest, index + 1, next, reversed, step)
      failure -> failure
    end
  end
end
