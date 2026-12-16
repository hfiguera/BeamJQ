defmodule BeamJQ.StreamFilterLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.Resolver

  laws "stream truncation frames" do
    law(truncate_stream_binds_the_depth_and_runs_the_source_on_null(stream, count, entry),
      ensures:
        case Resolver.truncate_stream_filter(stream, count, entry) do
          {:bind, depth_slot, :identity,
           {:pipe, {:literal, nil}, {:pipe, generator, {:bind, entry_slot, :identity, _}}}} ->
            {depth_slot, generator, entry_slot} === {count, stream, entry}
        end,
      proof: ~LEAN"""
      simp [«truncate_stream_binds_the_depth_and_runs_the_source_on_null:ensures/3»,
        Elixir.BeamJQ.Resolver.«truncate_stream_filter/3», Erlang.erlang.«=:=/2»]
      """
    )

    law(truncate_stream_drops_short_paths_and_replaces_only_the_path_field(stream, count, entry),
      ensures:
        case Resolver.truncate_stream_filter(stream, count, entry) do
          {:bind, _, _, {:pipe, _, {:pipe, _, {:bind, _, _, conditional}}}} ->
            conditional === truncation_branch(count, entry)
        end,
      proof: ~LEAN"""
      simp [«truncate_stream_drops_short_paths_and_replaces_only_the_path_field:ensures/3»,
        Elixir.BeamJQ.Resolver.«truncate_stream_filter/3», «truncation_branch/2», Erlang.erlang.«=:=/2»]
      """
    )
  end

  defp truncation_branch(count, entry) do
    zero = {:decimal, "0", 0, false, 0}

    {:conditional,
     {:binary, :gt, {:pipe, {:index, :identity, {:literal, zero}, false}, :length},
      {:variable, count}},
     {:setpath, {:literal, {:array, [zero]}},
      {:index, {:index, {:variable, entry}, {:literal, zero}, false},
       {:object,
        [{{:literal, "start"}, {:variable, count}}, {{:literal, "end"}, {:literal, nil}}]}, false}},
     :empty}
  end
end
