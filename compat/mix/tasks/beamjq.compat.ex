defmodule Mix.Tasks.Beamjq.Compat do
  use Mix.Task

  alias BeamJQ.Compatibility.{Fixtures, Reference, Report, Supplemental}

  @shortdoc "Runs the pinned jq compatibility baseline"
  @moduledoc """
  Runs the unchanged upstream language fixtures and additional filter cases.

      mix beamjq.compat --source .compat/source --jq .compat/jq

  The fixture source and executable default to the paths above.
  """

  @impl Mix.Task
  def run(args) do
    {options, positional} = OptionParser.parse!(args, strict: [source: :string, jq: :string])

    if positional != [], do: Mix.raise("unexpected arguments: #{Enum.join(positional, " ")}")

    Mix.Task.run("compile")

    reference =
      Reference.open!(options[:jq] || ".compat/jq", options[:source] || ".compat/source")

    Mix.shell().info("Reference baseline for #{Reference.version()}")

    fixture_suites =
      reference.source
      |> Fixtures.load!()
      |> Enum.map(fn suite -> {suite.name, Reference.fixtures(reference, suite)} end)

    suites = fixture_suites ++ [{"Supplemental filter cases", run_supplemental(reference)}]

    if Report.print(suites, Mix.shell()) == :error,
      do: Mix.raise("jq compatibility checks failed")
  end

  defp run_supplemental(reference) do
    name = "beamjq-#{System.pid()}-#{System.unique_integer([:positive])}"
    directory = Path.join(System.tmp_dir!(), name)
    File.mkdir!(directory)

    try do
      Enum.map(Supplemental.cases(), fn test ->
        actual = Reference.supplemental(reference, test, directory)
        {test.name, Supplemental.result(test, actual)}
      end)
    after
      File.rm_rf!(directory)
    end
  end
end
