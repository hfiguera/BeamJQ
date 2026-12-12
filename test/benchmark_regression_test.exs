Code.require_file("../bench/ci/regression.exs", __DIR__)

defmodule BeamJQ.BenchmarkRegressionTest do
  use ExUnit.Case, async: true

  alias BeamJQ.Bench.Regression

  setup do
    report = Path.expand("../bench/baselines/m18.json", __DIR__) |> File.read!() |> JSON.decode!()

    sample =
      Enum.find(report["results"], &(&1["name"] == "records.orders" and &1["size"] == 8000))

    %{baseline: %{report | "results" => [sample]}, reference: report}
  end

  test "each metric can block a repeated regression but a single outlier cannot", %{
    baseline: base
  } do
    for metric <-
          ~w(median_ns median_reductions estimated_allocated_bytes peak_observed_heap_bytes) do
      slow = update_in(base, ["results", Access.at(0), metric], &(&1 * 2))
      assert [] == Regression.check([base, slow, base, base])
      assert [message] = Regression.check([base, slow, base, slow])
      assert message =~ metric
      assert message =~ "records.orders"
    end
  end

  test "small absolute changes and the exact relative limit pass", %{baseline: base} do
    for {old, new} <- [{1_000, 100_000}, {1_000_000, 1_500_000}] do
      before = put_in(base, ["results", Access.at(0), "median_ns"], old)
      current = put_in(base, ["results", Access.at(0), "median_ns"], new)
      assert [] == Regression.check([before, current, before, current])
    end
  end

  test "incompatible builds, different cases and incomplete reports fail closed", %{
    baseline: base,
    reference: ref
  } do
    for broken <- [
          put_in(base, ["environment", "benchmark_sha256"], "other"),
          put_in(base, ["environment", "library_sha256"], "other"),
          put_in(base, ["settings", "samples"], 1),
          put_in(base, ["results", Access.at(0), "filter"], "."),
          put_in(base, ["results", Access.at(0), "median_ns"], nil),
          Map.update!(base, "results", &(&1 ++ &1))
        ] do
      assert_raise ArgumentError, fn -> Regression.check([base, base, base, broken]) end
    end

    assert_raise ArgumentError, ~r/missing M18/, fn -> Regression.coverage!(base, ref) end
  end
end
