defmodule BeamJQ.Compatibility.Upstream do
  @moduledoc false

  alias BeamJQ.{Comparison, Compatibility.Reference, Evaluator, JSON}

  @baseline Path.expand("upstream_gaps.txt", __DIR__)

  def results(suites, strict?, options \\ []) do
    known_gaps = if strict?, do: MapSet.new(), else: load_baseline()

    Reference.with_fixture_environment(fn ->
      Enum.map(suites, &suite_results(&1, options, known_gaps))
    end)
  end

  defp suite_results(suite, options, known_gaps) do
    results =
      Enum.map(suite.cases, fn fixture ->
        name = "#{suite.name}:#{fixture.line}"
        {name, classify(run(fixture, options), name, known_gaps)}
      end)

    {"BeamJQ upstream #{suite.name}", results}
  end

  defp load_baseline, do: @baseline |> File.read!() |> String.split() |> MapSet.new()

  defp classify({:fail, reason} = failure, name, known_gaps) do
    if MapSet.member?(known_gaps, name), do: {:skip, reason}, else: failure
  end

  defp classify(:pass, _name, _known_gaps), do: :pass

  defp run(%{filter: filter, expected: {:compile_error, _diagnostic}}, options) do
    case BeamJQ.compile(filter, options) do
      {:error, _message} -> :pass
      {:ok, _program} -> {:fail, "expected a compile error from #{inspect(filter)}"}
    end
  end

  defp run(%{filter: filter, inputs: inputs, expected: {:outputs, output_lines}}, options) do
    with {:ok, program} <- BeamJQ.compile(filter, options),
         {:ok, inputs} <- decode(inputs),
         {:ok, expected} <- decode(output_lines) do
      compare(program, inputs, expected)
    else
      {:error, %{message: message}} -> {:fail, message}
      {:error, message} -> {:fail, message}
    end
  end

  defp compare(program, inputs, expected) do
    # The native fixture harness treats a runtime error as the end of the
    # results. Supplemental tests compare runtime errors and partial outputs.
    actual =
      program
      |> Evaluator.events(inputs, false, time_zone: "UTC")
      |> Stream.take_while(&match?({:value, _}, &1))
      |> Enum.take(length(expected) + 1)
      |> Enum.map(&elem(&1, 1))

    if length(expected) == length(actual) and equal_outputs?(expected, actual) do
      :pass
    else
      {:fail, "expected #{JSON.encode(expected)}\ngot      #{JSON.encode(actual)}"}
    end
  end

  defp equal_outputs?(expected, actual) do
    Enum.zip(expected, actual)
    |> Enum.all?(fn {expected, actual} -> Comparison.compare(expected, actual) == :eq end)
  end

  defp decode(lines) do
    Enum.reduce_while(lines, {:ok, []}, fn line, {:ok, values} ->
      case JSON.decode(line) do
        {:ok, value} -> {:cont, {:ok, [value | values]}}
        {:error, _reason} = error -> {:halt, error}
      end
    end)
    |> case do
      {:ok, reversed} -> {:ok, Enum.reverse(reversed)}
      {:error, _reason} = error -> error
    end
  end
end
