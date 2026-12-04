defmodule BeamJQ.AssignmentLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.Assignment

  laws "assignment update effects" do
    postlude("assignment_laws")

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
  end

  defp observe({output, source}), do: {output, %{source: source}}
  defp record_write(root, path, value), do: {:ok, {root, path, value}}
end
