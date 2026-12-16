defmodule BeamJQ.Evaluator.Assignment do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  alias BeamJQ.Evaluator.Search
  alias BeamJQ.Path

  def compound_update(:alternative, value), do: {:alternative, :identity, {:literal, value}}

  def compound_update(operator, value), do: {:binary, operator, :identity, {:literal, value}}

  def apply_paths(scan, root, operation, deletions, advance, edit) do
    case advance.(scan) do
      {:halt, %{source: source}} ->
        {{:ok, root, deletions}, source}

      {[{:value, path}], next_scan} ->
        case edit.(root, path, operation, deletions, next_scan) do
          {{:ok, updated, deferred}, source} ->
            apply_paths(
              %{next_scan | source: source},
              updated,
              operation,
              deferred,
              advance,
              edit
            )

          failure ->
            failure
        end

      {[error], %{source: source}} ->
        {error, source}
    end
  end

  def update(scan, root, path, deletions, advance, put) do
    advance
    |> Search.first(scan)
    |> finish_update(root, path, deletions, put)
  end

  def update_path(root, path, deletions, source, prepare, advance) do
    case Path.get(root, path) do
      {:ok, current} -> update(prepare.(current), root, path, deletions, advance, &Path.set/3)
      {:error, _} = error -> {error, source}
    end
  end

  def write_literal(root, path, value, deletions, source) do
    write(root, path, value, deletions, source, &Path.set/3)
  end

  def write(root, path, value, deletions, source, put) do
    case put.(root, path, value) do
      {:ok, updated} -> {{:ok, updated, deletions}, source}
      {:error, _} = error -> {error, source}
    end
  end

  defverified finish_update({:halt, %{source: source}}, root, path, deletions, _put),
    do: {{:ok, root, [path | deletions]}, source}

  defverified finish_update({[{:value, value}], %{source: source}}, root, path, deletions, put),
    do: write(root, path, value, deletions, source, put)

  defverified finish_update({[error], %{source: source}}, _root, _path, _deletions, _put),
    do: {error, source}
end
