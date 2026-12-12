defmodule BeamJQ.ArrayCollectorLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Evaluator.{ArrayCollector, Projection}
  @compile {:no_warn_undefined, {Projection, :build_public, 4}}

  laws "array collector" do
    postlude("array_collector_laws")
    termination_suffix(&ArrayCollector.collect/3, ~LEAN"partial_fixpoint")
    termination_suffix(&Projection.collect/3, ~LEAN"partial_fixpoint")
    termination_suffix(&Projection.build_public/4, ~LEAN"partial_fixpoint")
    termination_suffix(&__MODULE__.proper_list?/1, ~LEAN"partial_fixpoint")

    law(collects_list(items),
      requires: proper_list?(items),
      expects: ArrayCollector.collect(&advance_list/1, items) === {{:value, {:array, items}}, []},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => collects_list_law depth items requires⟩
      """
    )

    law(discards_partial_array(first, error, rest),
      expects:
        ArrayCollector.collect(&advance_events/1, [{:value, first}, {:error, error} | rest]) ===
          {{:error, error}, rest},
      proof: ~LEAN"""
      exact ⟨0, fun depth _ => discards_partial_array_law depth first error rest⟩
      """
    )

    law(first_field_error_stops_pair(reason),
      expects:
        Projection.build_public(
          [{"k", &result/1}, {"k", &success/1}],
          {:error, reason},
          %{},
          &result/1
        ) ===
          {:error, reason},
      proof: ~LEAN"""
      refine ⟨0, fun depth _ => ?_⟩
      unfold Lynx.apply «first_field_error_stops_pair:ensures/1»
      simp [Elixir.BeamJQ.Evaluator.Projection.«build_public/4», «result/1», Erlang.erlang.«=:=/2»]
      """
    )

    law(projection_preserves_list(items),
      requires: proper_list?(items),
      expects: Projection.map(items, &success/1) === {:ok, {:array, items}},
      proof: ~LEAN"exact ⟨0, fun depth _ => projection_list_law depth items requires⟩"
    )

    law(projection_skips_unselected_items(first, last),
      expects:
        Projection.map([{:ok, first}, :skip, {:ok, last}], &result/1) ===
          {:ok, {:array, [first, last]}},
      proof: ~LEAN"exact ⟨0, fun depth _ => projection_skip_law depth first last⟩"
    )

    law(projection_stops_at_error(first, reason, rest),
      expects:
        Projection.map([{:ok, first}, {:error, reason} | rest], &result/1) === {:error, reason},
      proof: ~LEAN"exact ⟨0, fun depth _ => projection_error_law depth first reason rest⟩"
    )
  end

  defp success(value), do: {:ok, value}
  defp result(value), do: value

  defp proper_list?([]), do: true
  defp proper_list?([_ | rest]), do: proper_list?(rest)
  defp proper_list?(_other), do: false

  defp advance_list([]), do: {:halt, []}
  defp advance_list([first | remaining]), do: {[{:value, first}], remaining}

  defp advance_events([event | remaining]), do: {[event], remaining}
end
