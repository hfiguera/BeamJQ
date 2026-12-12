Code.require_file("../bench/stress/suite.exs", __DIR__)

defmodule BeamJQ.BenchmarkStressTest do
  use ExUnit.Case, async: true
  alias BeamJQ.Bench.Stress

  test "streams, early resource closures and large-array checks sample one worker per workload" do
    report = Stress.run(%{rounds: 6, array_size: 31, lines_per_round: 20, halts_per_round: 4})

    assert Enum.map(report.results, &{&1.name, &1.completed}) == [
             json_stream: 120,
             early_halt: 24,
             arrays: 24
           ]

    for row <- report.results do
      assert length(row.samples) == 6
      assert Enum.all?(row.samples, &(&1.process > 0 and &1.binary >= 0))
    end

    assert :ok = Stress.check!(report)
  end

  test "one temporary spike passes but sustained process growth fails" do
    low = %{process: 256, binary: 0}
    high = %{low | process: 3_000_000}
    assert :ok = check([low, low, low, low, high, low])

    assert_raise RuntimeError, ~r/process bytes/, fn ->
      check([low, low, low, low, high, high])
    end
  end

  test "a retained off-heap binary is visible after forced collections" do
    samples =
      Task.async(fn ->
        before = for _ <- 1..3, do: Stress.snapshot()
        Process.put(:held, :binary.copy("x", 2_000_000))
        before ++ for _ <- 1..3, do: Stress.snapshot()
      end)
      |> Task.await()

    assert_raise RuntimeError, ~r/binary bytes/, fn -> check(samples) end
  end

  defp check(samples) do
    row = %{name: :example, growth_bytes: Stress.growth(samples)}
    Stress.check!(%{growth_limit_bytes: 1_048_576, results: [row]})
  end
end
