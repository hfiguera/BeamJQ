Code.require_file("../runner.exs", __DIR__)

defmodule BeamJQ.Bench.Stress do
  @moduledoc "Long-lived worker checks for large arrays, streaming, and early closure."

  alias BeamJQ.Bench.{Runner, Scenarios}

  @settings %{rounds: 20, array_size: 100_000, lines_per_round: 50_000, halts_per_round: 500}
  @arrays ~w(navigation.indexed assignments.nested collections.sort collections.subtract)
  @growth_limit 1_048_576
  @payload String.duplicate("a", 512)

  def run(settings \\ @settings) do
    environment = Runner.environment(nil)
    results = for name <- [:json_stream, :early_halt, :arrays], do: measure(name, settings)

    %{
      environment: environment,
      settings: settings,
      growth_limit_bytes: @growth_limit,
      results: results
    }
  end

  # The caller holds the history so the measured process cannot retain it.
  defp measure(name, %{rounds: rounds} = settings) when rounds >= 6 do
    parent = self()
    tag = make_ref()
    checkpoint = fn -> send(parent, {tag, snapshot()}) end
    task = Task.async(fn -> run_case(name, settings, checkpoint) end)
    count = Task.await(task, :infinity)

    samples =
      for _ <- 1..rounds do
        receive do
          {^tag, sample} -> sample
        after
          0 -> raise "missing checkpoint for #{name}"
        end
      end

    %{name: name, completed: count, samples: samples, growth_bytes: growth(samples)}
  end

  def snapshot do
    :erlang.garbage_collect()
    info = Process.info(self(), [:memory, :binary])
    binaries = info[:binary] |> Enum.uniq_by(&elem(&1, 0)) |> Enum.sum_by(&elem(&1, 1))
    %{process: info[:memory], binary: binaries}
  end

  def growth(samples) when length(samples) >= 6 do
    for field <- [:process, :binary], into: %{} do
      first = median(Enum.take(samples, 3), field)
      last = median(Enum.take(samples, -3), field)
      {field, last - first}
    end
  end

  defp median(samples, field),
    do: samples |> Enum.map(&Map.fetch!(&1, field)) |> Enum.sort() |> Enum.at(1)

  def check!(report) do
    for row <- report.results,
        {field, change} <- row.growth_bytes,
        change > report.growth_limit_bytes do
      raise "#{row.name} retained #{change} more #{field} bytes"
    end

    :ok
  end

  defp run_case(:json_stream, settings, checkpoint) do
    {:ok, program} = BeamJQ.compile("fromjson | [.id, (.payload | utf8bytelength)]")
    interval = settings.lines_per_round
    total = settings.rounds * interval
    lines = Stream.map(1..total, fn id -> ~s|{"id":#{id},"payload":"#{@payload}"}| end)

    ^total =
      Enum.reduce(BeamJQ.stream(program, lines), 0, fn row, previous ->
        id = previous + 1
        unless row === [id, byte_size(@payload)], do: raise("unexpected log output at #{id}")
        if rem(id, interval) == 0, do: checkpoint.()
        id
      end)
  end

  defp run_case(:early_halt, settings, checkpoint) do
    {:ok, program} = BeamJQ.compile("., inputs")

    for _ <- 1..settings.rounds do
      for _ <- 1..settings.halts_per_round, do: take_one(program)
      checkpoint.()
    end

    settings.rounds * settings.halts_per_round
  end

  defp run_case(:arrays, settings, checkpoint) do
    jobs = Enum.filter(Scenarios.all(), &(elem(&1, 0) in @arrays))

    for _ <- 1..settings.rounds do
      for job <- jobs, do: verify_array(job, settings.array_size)
      checkpoint.()
    end

    settings.rounds * length(jobs)
  end

  defp take_one(program) do
    owner = self()
    ref = make_ref()

    resource =
      Stream.resource(
        fn -> 0 end,
        fn
          0 -> {[:binary.copy("x", 8192)], 1}
          _ -> raise "read beyond first value"
        end,
        fn count -> send(owner, {ref, count}) end
      )

    [result] = Enum.take(BeamJQ.stream(program, resource), 1)
    8192 = byte_size(result)

    receive do
      {^ref, 1} -> :ok
    after
      0 -> raise "early halt left the input open"
    end
  end

  defp verify_array(job, size) do
    {run, verify} = Scenarios.prepare(job, size, nil, nil)
    verify.(run.())
  end
end
