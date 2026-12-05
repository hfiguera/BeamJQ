defmodule BeamJQ.SQLFilterLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.{Object, Resolver}

  laws "index, join, and stream membership lowering" do
    law(index_assigns_each_original_row_to_its_stringified_key(stream, key, slot),
      expects:
        Resolver.index_rows_filter(stream, key, slot) ===
          {:fold, stream, slot, {:literal, %Object{}},
           {:assignment, :assign,
            {:index, :identity, {:pipe, {:variable, slot}, {:pipe, key, :tostring}}, false},
            {:variable, slot}}, :reduce},
      proof: ~LEAN"""
      simp [«index_assigns_each_original_row_to_its_stringified_key:ensures/3»,
        Elixir.BeamJQ.Resolver.«index_rows_filter/3», Erlang.erlang.«=:=/2»]
      """
    )

    law(
      join_binds_the_index_before_collecting_emitting_or_projecting(
        index,
        slot,
        stream,
        key,
        project
      ),
      expects:
        {Resolver.sql_join_filter(index, slot, stream, key, :collect),
         Resolver.sql_join_filter(index, slot, stream, key, :emit),
         Resolver.sql_join_filter(index, slot, stream, key, {:project, project})} ===
          {{:bind, slot, index, {:array, {:pipe, stream, row_pair(slot, key)}}},
           {:bind, slot, index, {:pipe, stream, row_pair(slot, key)}},
           {:bind, slot, index, {:pipe, stream, {:pipe, row_pair(slot, key), project}}}},
      proof: ~LEAN"""
      simp [«join_binds_the_index_before_collecting_emitting_or_projecting:ensures/5»,
        Elixir.BeamJQ.Resolver.«sql_join_filter/5», «row_pair/2», Erlang.erlang.«=:=/2»]
      """
    )

    law(membership_quantifies_equality_results_in_order(source, target),
      expects:
        Resolver.membership_filter(source, target) ===
          {:quantify, true, {:binary, :eq, source, target}, :identity},
      proof: ~LEAN"""
      simp [«membership_quantifies_equality_results_in_order:ensures/2»,
        Elixir.BeamJQ.Resolver.«membership_filter/2», Erlang.erlang.«=:=/2»]
      """
    )
  end

  defp row_pair(slot, key) do
    {:array, {:comma, [:identity, {:index, {:variable, slot}, key, false}]}}
  end
end
