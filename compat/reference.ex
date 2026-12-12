defmodule BeamJQ.Compatibility.Reference do
  @moduledoc false

  @version "jq-1.8.2"
  @environment [{"LC_ALL", "C"}, {"PAGER", "less"}, {"TZ", "UTC"}]
  @test_header ~r/^Test #(\d+): .* at line number (\d+)$/
  @summary ~r/^(\d+) of (\d+) tests passed \(\d+ malformed, 0 skipped\)$/m

  def open!(executable, source) do
    executable = Path.expand(executable)
    source = Path.expand(source)

    case System.cmd(executable, ["--version"], stderr_to_stdout: true) do
      {@version <> "\n", 0} ->
        %{executable: executable, source: source}

      {output, status} ->
        Mix.raise(
          "expected #{@version} at #{executable}, got #{inspect(output)} (exit #{status})"
        )
    end
  rescue
    error in ErlangError ->
      Mix.raise("could not execute #{executable}: #{Exception.message(error)}")
  end

  def version, do: @version

  # The manual fixtures read PAGER through both $ENV and env. Give the
  # in-process evaluator the same environment as the jq subprocess.
  def with_fixture_environment(fun) do
    previous = Enum.map(@environment, fn {key, _} -> {key, System.get_env(key)} end)

    try do
      System.put_env(@environment)
      fun.()
    after
      System.put_env(previous)
    end
  end

  def fixtures(reference, suite) do
    {output, exit_status} =
      System.cmd(
        reference.executable,
        ["-L", modules(reference), "--run-tests", suite.path],
        cd: reference.source,
        env: @environment,
        stderr_to_stdout: true
      )

    fixture_results(suite, output, exit_status)
  end

  def fixture_results(suite, output, exit_status) do
    blocks = Regex.split(~r/(?=^Test #\d+: )/m, output)
    [preamble | blocks] = blocks

    records = Enum.map(blocks, &read_record/1)

    expected =
      Enum.map(Enum.with_index(suite.cases, 1), fn {test, index} -> {index, test.line} end)

    results =
      with true <- preamble == "",
           true <- Enum.map(records, &elem(&1, 0)) == expected,
           [_, passed, total] <- Regex.run(@summary, output),
           true <- String.to_integer(total) == length(expected) do
        Enum.map(records, fn {{_index, line}, result} -> {"#{suite.name}:#{line}", result} end)
        |> verify_summary(String.to_integer(passed), exit_status)
      else
        _ -> :invalid
      end

    case results do
      :invalid ->
        Mix.raise(
          "unexpected #{@version} report for #{suite.name} (exit #{exit_status})\n#{output}"
        )

      results ->
        results
    end
  end

  def supplemental(reference, test, directory) do
    {stdin, stderr} = {Path.join(directory, "input"), Path.join(directory, "stderr")}
    File.write!(stdin, Enum.map(test.inputs, &[JSON.encode!(&1), "\n"]))

    args =
      ["-Mc", "-L", modules(reference)] ++
        null_input_flag(test) ++ binding_args(test.bindings) ++ ["--", test.filter]

    {stdout, status} =
      System.cmd(
        "sh",
        [
          "-c",
          ~S(in=$1; err=$2; shift 2; exec "$@" <"$in" 2>"$err"),
          "beamjq-reference",
          stdin,
          stderr,
          reference.executable | args
        ],
        cd: reference.source,
        env: Map.to_list(Map.merge(Map.new(@environment), Map.new(test.env)))
      )

    %{outputs: decode_outputs!(stdout), status: status, stderr: File.read!(stderr)}
  end

  defp null_input_flag(%{null_input: true}), do: ["-n"]
  defp null_input_flag(_test), do: []

  defp binding_args(bindings) do
    Enum.flat_map(bindings, fn {name, value} -> ["--argjson", name, JSON.encode!(value)] end)
  end

  defp modules(reference), do: Path.join(reference.source, "tests/modules")

  defp decode_outputs!(stdout) do
    stdout
    |> String.split("\n", trim: true)
    |> Enum.map(&JSON.decode!/1)
  end

  defp read_record(block) do
    [header | body] = String.split(block, "\n")

    case Regex.run(@test_header, header) do
      [_, index, line] ->
        result =
          if Enum.any?(body, &String.starts_with?(&1, "*** ")) do
            details = Enum.take_while(body, &(not Regex.match?(@summary, &1)))
            {:fail, details |> Enum.join("\n") |> String.trim_trailing()}
          else
            :pass
          end

        {{String.to_integer(index), String.to_integer(line)}, result}

      nil ->
        {:invalid, :invalid}
    end
  end

  defp verify_summary(results, passed, exit_status) do
    observed = Enum.count(results, fn {_name, result} -> result == :pass end)
    clean? = passed == length(results)

    if observed == passed and clean? == (exit_status == 0), do: results, else: :invalid
  end
end
