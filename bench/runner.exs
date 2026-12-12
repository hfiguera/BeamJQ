Code.require_file("scenarios.exs", __DIR__)
Code.require_file("measure.exs", __DIR__)

defmodule BeamJQ.Bench.Runner do
  @moduledoc false
  alias BeamJQ.Bench.{Measure, Scenarios}

  @options [
    only: :string,
    sizes: :string,
    samples: :integer,
    warmup: :integer,
    output: :string,
    jq: :string
  ]
  @jq_version "jq-1.8.2"

  def main(args, suite \\ Scenarios) do
    unless Mix.env() == :prod,
      do: Mix.raise("Run with MIX_ENV=prod mix run --no-start bench/run.exs")

    config = parse!(args, suite)
    report = run(config)

    if config.output do
      File.mkdir_p!(Path.dirname(config.output))
      File.write!(config.output, encode(report), [:exclusive])
      IO.puts("Saved #{config.output}")
    end
  end

  # Encode Elixir nil as JSON null before using the OTP pretty printer.
  def encode(report), do: report |> JSON.encode!() |> :json.decode() |> :json.format()

  def parse!(args, suite \\ Scenarios) do
    {opts, rest} = OptionParser.parse!(args, strict: @options)
    if rest != [], do: Mix.raise("Unexpected arguments: #{inspect(rest)}")

    if opts[:output] && File.exists?(opts[:output]),
      do: Mix.raise("Output already exists: #{opts[:output]}")

    if opts[:jq] && suite != Scenarios, do: Mix.raise("--jq only applies to the core suite")
    jq = if opts[:jq], do: Path.expand(opts[:jq])

    settings(opts)
    |> Map.merge(%{
      suite: suite,
      jq: jq,
      workloads: select(suite, opts[:only], jq),
      output: opts[:output]
    })
  end

  defp settings(opts) do
    sizes =
      String.split(opts[:sizes] || "32,1000,2000,4000,8000", ",")
      |> Enum.map(&String.to_integer/1)

    samples = opts[:samples] || 7
    warmup = opts[:warmup] || 2

    if warmup < 0 or samples < 1 or Enum.any?(sizes, &(&1 < 1)) do
      Mix.raise("Sizes and samples must be positive and warmup must be nonnegative")
    end

    %{sizes: Enum.uniq(sizes), warmup: warmup, samples: samples}
  rescue
    ArgumentError -> Mix.raise("Expected comma-separated positive integers in --sizes")
  end

  defp select(suite, only, jq) do
    available = Enum.reject(suite.all(), fn {_, kind, _} -> kind == :jq and is_nil(jq) end)
    names = Enum.map(available, &elem(&1, 0))
    selected = if only, do: String.split(only, ","), else: names

    if selected -- names != [] do
      Mix.raise(
        "Choose unique scenarios from #{Enum.join(names, ", ")}. Enable json.jq with --jq PATH."
      )
    end

    Enum.filter(available, fn {name, _, _} -> name in selected end)
  end

  def run(config) do
    environment = environment(config.jq)

    directory =
      Path.join(
        System.tmp_dir!(),
        "beamjq-bench-#{System.pid()}-#{System.unique_integer([:positive])}"
      )

    File.mkdir!(directory)

    try do
      IO.puts(
        "scenario                size       median ms     reductions     est. alloc B     peak heap B"
      )

      results =
        for {name, kind, source} = scenario <- config.workloads,
            n <- if(kind == :compile, do: [nil], else: config.sizes) do
          operation = Scenarios.prepare(scenario, n, directory, config.jq, config.suite)
          stats = Measure.run(operation, kind, config.warmup, config.samples)
          print_row(name, n, stats)
          Map.merge(stats, %{name: name, size: n, kind: kind, filter: source})
        end

      %{
        schema: 1,
        environment: environment,
        settings: Map.take(config, [:sizes, :samples, :warmup]),
        results: results
      }
    after
      File.rm_rf!(directory)
    end
  end

  defp print_row(name, n, stats) do
    ms = Float.round(stats.median_ns / 1_000_000, 6)

    values = [
      n,
      ms,
      stats[:median_reductions],
      stats[:estimated_allocated_bytes],
      stats[:peak_observed_heap_bytes]
    ]

    cells =
      for {value, width} <- Enum.zip(values, [7, 16, 15, 17, 16]) do
        String.pad_leading(to_string(value || "-"), width)
      end

    IO.puts([String.pad_trailing(name, 21), cells])
  end

  defp environment(jq) do
    otp =
      Path.join([to_string(:code.root_dir()), "releases", System.otp_release(), "OTP_VERSION"])

    %{
      started_at: DateTime.utc_now() |> DateTime.to_iso8601(),
      revision: command("git", ["rev-parse", "HEAD"]),
      library_sha256: digest(Path.wildcard("lib/**/*.ex") ++ ["mix.exs", "mix.lock"]),
      benchmark_sha256: digest(Path.wildcard("bench/**/*.exs")),
      elixir: System.version(),
      otp: if(File.exists?(otp), do: String.trim(File.read!(otp)), else: System.otp_release()),
      erts: to_string(:erlang.system_info(:version)),
      architecture: to_string(:erlang.system_info(:system_architecture)),
      emulator: :erlang.system_info(:emu_flavor),
      schedulers_online: :erlang.system_info(:schedulers_online),
      word_bytes: :erlang.system_info(:wordsize),
      os: command("uname", ["-sr"]),
      cpu: cpu(),
      mix_env: Mix.env(),
      jq: reference(jq)
    }
  end

  defp cpu do
    case :os.type() do
      {:unix, :darwin} ->
        command("sysctl", ["-n", "machdep.cpu.brand_string"])

      {:unix, :linux} ->
        if File.exists?("/proc/cpuinfo") do
          Enum.find_value(File.stream!("/proc/cpuinfo"), &cpu_model/1)
        end

      _ ->
        nil
    end
  end

  defp cpu_model(line) do
    case String.split(line, ":", parts: 2) do
      [key, model] -> if String.trim(key) == "model name", do: String.trim(model)
      _ -> nil
    end
  end

  defp command(name, args) do
    with path when is_binary(path) <- System.find_executable(name),
         {output, 0} <- System.cmd(path, args, stderr_to_stdout: true) do
      String.trim(output)
    else
      _ -> nil
    end
  end

  defp reference(nil), do: nil

  defp reference(executable) do
    unless command(executable, ["--version"]) == @jq_version do
      Mix.raise("Expected #{@jq_version} at #{executable}")
    end

    %{version: @jq_version, sha256: sha256(File.read!(executable))}
  end

  defp digest(paths) do
    sha256(Enum.map(paths, fn path -> [path, 0, File.read!(path), 0] end))
  end

  defp sha256(data), do: :crypto.hash(:sha256, data) |> Base.encode16(case: :lower)
end
