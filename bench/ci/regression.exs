defmodule BeamJQ.Bench.Regression do
  @moduledoc false

  # Both the relative limit and the absolute increase must be exceeded.
  @limits [
    {"median_ns", 1.50, 100_000},
    {"median_reductions", 1.20, 2_000},
    {"estimated_allocated_bytes", 1.25, 65_536},
    {"peak_observed_heap_bytes", 1.50, 131_072}
  ]
  @environment ~w(benchmark_sha256 architecture cpu os elixir otp erts schedulers_online emulator word_bytes mix_env)

  # The historical file defines coverage, never timing thresholds.
  def coverage!(report, reference) do
    required =
      reference["results"]
      |> Enum.filter(&(&1["kind"] != "jq" and &1["size"] in [nil, 1000, 8000]))
      |> Enum.map(&key/1)

    missing = required -- Map.keys(index(report))
    if missing != [], do: raise(ArgumentError, "missing M18 cases #{inspect(missing)}")
  end

  def check([before1, after1, before2, after2] = reports) do
    unless library(before1) == library(before2) and library(after1) == library(after2),
      do: raise(ArgumentError, "library changed between passes")

    [baseline, candidate, repeat, confirmation] = Enum.map(reports, &index/1)
    keys = Map.keys(baseline) |> Enum.sort()

    unless Enum.all?(reports, &(metadata(&1) == metadata(before1))) and
             Enum.all?([candidate, repeat, confirmation], &(Enum.sort(Map.keys(&1)) == keys)) do
      raise ArgumentError, "benchmark cases, settings or environments differ"
    end

    for key <- keys,
        {metric, factor, floor} <- @limits,
        first = pair(baseline, candidate, key, metric),
        second = pair(repeat, confirmation, key, metric),
        slower?(first, factor, floor) and slower?(second, factor, floor) do
      {name, size, _, _} = key
      "#{name} (#{size || "fixed"}) #{metric} increased #{change(first)} and #{change(second)}"
    end
  end

  defp metadata(%{"environment" => env, "settings" => settings}) do
    {settings, Enum.map(@environment, &Map.fetch!(env, &1))}
  end

  defp library(%{"environment" => %{"library_sha256" => hash}}), do: hash

  defp key(%{"name" => name, "size" => size, "kind" => kind, "filter" => filter}),
    do: {name, size, kind, filter}

  defp index(%{"schema" => 1, "results" => [_ | _] = rows}) do
    by_key = Map.new(rows, &{key(&1), &1})

    if map_size(by_key) != length(rows), do: raise(ArgumentError, "duplicate benchmark case")
    by_key
  end

  defp pair(before, current, key, metric) do
    {value(before[key], metric), value(current[key], metric)}
  end

  defp value(row, metric) do
    case Map.fetch!(row, metric) do
      n when is_integer(n) and n >= 0 -> n
      _ -> raise ArgumentError, "invalid #{metric}"
    end
  end

  defp slower?({old, new}, factor, floor), do: new > old * factor and new - old > floor
  defp change({old, new}), do: "from #{old} to #{new}"
end
