defmodule BeamJQ.Bench.Compare do
  @moduledoc false

  def main([before_path, after_path]) do
    before_report = load(before_path)
    after_report = load(after_path)
    check_environment(before_report["environment"], after_report["environment"])

    baseline = Map.new(before_report["results"], &{key(&1), &1})

    IO.puts(
      "scenario                size       before ms        after ms       time      work     alloc      peak     final"
    )

    for row <- after_report["results"] do
      previous = baseline[key(row)] || raise "no baseline for #{inspect(key(row))}"
      print(previous, row)
    end
  end

  def main(_), do: raise("Usage: elixir bench/compare.exs BASELINE.json CURRENT.json")

  defp key(row), do: {row["name"], row["size"], row["kind"], row["filter"]}

  defp load(path) do
    %{"schema" => 1} = path |> File.read!() |> JSON.decode!()
  end

  defp check_environment(before_env, after_env) do
    for field <-
          ~w(benchmark_sha256 architecture cpu os elixir otp schedulers_online emulator mix_env),
        before_env[field] != after_env[field] do
      IO.puts(:stderr, "Warning: #{field} differs between reports")
    end
  end

  defp print(previous, row) do
    ratios =
      for metric <-
            ~w(median_ns median_reductions estimated_allocated_bytes peak_observed_heap_bytes final_live_heap_bytes) do
        ratio(previous[metric], row[metric]) |> String.pad_leading(10)
      end

    IO.puts([
      String.pad_trailing(row["name"], 21),
      String.pad_leading(to_string(row["size"] || "-"), 7),
      milliseconds(previous),
      milliseconds(row),
      ratios
    ])
  end

  defp milliseconds(row) do
    :erlang.float_to_binary(row["median_ns"] / 1_000_000, decimals: 6) |> String.pad_leading(16)
  end

  defp ratio(old, new) when is_number(old) and old > 0 and is_number(new),
    do: :erlang.float_to_binary(new / old, decimals: 3) <> "x"

  defp ratio(_, _), do: "-"
end

BeamJQ.Bench.Compare.main(System.argv())
