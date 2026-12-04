defmodule BeamJQ.AssignmentLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Assignment

  laws "assignment update effects" do
    postlude("assignment_laws")
    termination_suffix(&Assignment.apply_paths/6, ~LEAN"partial_fixpoint")

    law(map_values_resolves_to_iteration_updates(filter),
      expects:
        BeamJQ.Resolver.map_values_filter(filter) === {:assignment, :update, :iterate, filter},
      proof: ~LEAN"exact map_values_lowering_law _"
    )

    law(
      map_values_empty_update_preserves_the_next_index(
        first,
        second,
        third,
        rest,
        source,
        pipeline,
        pending,
        context
      ),
      expects:
        case Assignment.update(
               {:halt, source},
               {:array, [first, second, third | rest]},
               [0],
               [],
               &observe/1,
               &record_write/3
             ) do
          {{:ok, {:array, [_ | tail]}, [[0]]}, _} ->
            BeamJQ.Evaluator.Core.array_item(tail, 1, pipeline, pending, context)
        end ===
          {:emit, second, [{:array_items, {[third | rest], 2}, pipeline, context} | pending]},
      proof: ~LEAN"exact ⟨0, fun depth _ => next_index_law depth _ _ _ _ _ _ _ _⟩"
    )

    law(update_writes_first_value(root, path, value, deletions, source),
      expects:
        Assignment.update(
          {[{:value, value}], source},
          root,
          path,
          deletions,
          &observe/1,
          &record_write/3
        ) === {{:ok, {root, path, value}, deletions}, source},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => update_writes_first_law depth root path value deletions source⟩
      """
    )

    law(empty_update_defers_deletion(root, path, deletions, source),
      expects:
        Assignment.update({:halt, source}, root, path, deletions, &observe/1, &record_write/3) ===
          {{:ok, root, [path | deletions]}, source},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => empty_update_law depth root path deletions source⟩
      """
    )

    law(update_preserves_error_and_source(root, path, deletions, error, source),
      expects:
        Assignment.update(
          {[{:error, error}], source},
          root,
          path,
          deletions,
          &observe/1,
          &record_write/3
        ) ===
          {{:error, error}, source},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => update_error_law depth root path deletions error source⟩
      """
    )

    law(assignments_resume_each_path_with_the_new_source(root, deletions),
      expects:
        Assignment.apply_paths(
          %{source: :left},
          root,
          :update,
          deletions,
          &next_path/1,
          &record_edit/5
        ) ===
          {{:ok, [:right, :left | root], [:right, :left | deletions]}, :done},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => paths_resume_law depth root deletions⟩
      """
    )
  end

  defp observe({output, source}), do: {output, %{source: source}}
  defp record_write(root, path, value), do: {:ok, {root, path, value}}

  defp next_path(%{source: :done}), do: {:halt, %{source: :done}}
  defp next_path(%{source: path}), do: {[{:value, path}], %{source: path}}

  defp record_edit(root, path, :update, deletions, %{source: path}) do
    next = if path == :left, do: :right, else: :done
    {{:ok, [path | root], [path | deletions]}, next}
  end
end
