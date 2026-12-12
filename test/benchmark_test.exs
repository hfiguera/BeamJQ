Code.require_file("../bench/extended/workloads.exs", __DIR__)
Code.require_file("../bench/runner.exs", __DIR__)

defmodule BeamJQ.BenchmarkTest do
  use ExUnit.Case, async: true
  import ExUnit.CaptureIO

  alias BeamJQ.Bench.{Measure, Runner, Scenarios, Workloads}

  test "extended fixtures check each output against independent expected values" do
    for workload <- Workloads.all() do
      {run, verify} = Scenarios.prepare(workload, 11, nil, nil, Workloads)
      verify.(run.())

      if elem(workload, 1) != :compile do
        assert_raise RuntimeError, ~r/unexpected output/, fn -> verify.([]) end
      end
    end
  end

  test "extended reports profile live heap boundaries at each size" do
    config = Runner.parse!(~w(--sizes 1,16 --samples 1 --warmup 0), Workloads)

    capture_io(fn ->
      report = Runner.run(config)
      assert length(report.results) == 2 * length(Workloads.all()) - 1

      for row <- report.results do
        assert row.initial_live_heap_bytes > 0
        assert row.final_live_heap_bytes > 0

        assert row.peak_above_initial_bytes ==
                 max(row.peak_observed_heap_bytes - row.initial_live_heap_bytes, 0)
      end
    end)

    assert_raise Mix.Error, fn -> Runner.parse!(~w(--jq unused), Workloads) end
    assert_raise Mix.Error, fn -> Runner.parse!(~w(--only logs.all)) end
    assert [{"logs.all", :evaluate, _}] = Runner.parse!(~w(--only logs.all), Workloads).workloads
  end

  test "every in-process scenario validates its results and emits a JSON report" do
    config = Runner.parse!(~w(--sizes 1,8 --samples 2 --warmup 0))

    capture_io(fn ->
      report = Runner.run(config) |> Runner.encode() |> IO.iodata_to_binary() |> JSON.decode!()
      assert report["schema"] == 1
      assert report["settings"] == %{"sizes" => [1, 8], "samples" => 2, "warmup" => 0}
      assert report["environment"]["jq"] == nil
      assert length(report["results"]) == 2 * length(config.workloads) - 1

      for row <- report["results"] do
        assert is_nil(row["size"]) == (row["kind"] == "compile")
        assert [a, b] = row["time_ns"]
        assert row["median_ns"] == div(a + b, 2)
        assert [a, b] = row["reductions"]
        assert row["median_reductions"] == div(a + b, 2)
        assert row["estimated_allocated_bytes"] >= 0
        assert row["peak_observed_heap_bytes"] > 0
        assert row["garbage_collections"] >= 0
      end
    end)
  end

  test "a changed output fails the workload instead of publishing a timing" do
    job = Scenarios.prepare({"arithmetic.map", :evaluate, "."}, 3, nil, nil)

    assert_raise RuntimeError, ~r/unexpected output for arithmetic.map/, fn ->
      Measure.run(job, :evaluate, 0, 1)
    end
  end

  test "validation runs for warmups, timed samples and the separate heap profile" do
    parent = self()
    job = {fn -> :result end, fn :result -> send(parent, :verified) end}
    Measure.run(job, :evaluate, 2, 3)
    for _ <- 1..6, do: assert_received(:verified)
    refute_received :verified
  end

  test "selection is explicit and invalid runs are rejected" do
    config = Runner.parse!(~w(--only assignments.values --sizes 4,8))
    assert [{"assignments.values", :evaluate, _}] = config.workloads
    assert config.sizes == [4, 8]

    for args <- [
          ~w(--sizes 0),
          ~w(--sizes abc),
          ~w(--samples 0),
          ~w(--only json.jq),
          ~w(--only missing),
          ~w(--output mix.exs)
        ] do
      assert_raise Mix.Error, fn -> Runner.parse!(args) end
    end
  end
end
