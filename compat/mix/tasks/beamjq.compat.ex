defmodule Mix.Tasks.Beamjq.Compat do
  use Mix.Task

  alias BeamJQ.Compatibility.{Fixtures, Reference, Report, Supplemental, Upstream}

  @shortdoc "Runs the pinned jq baseline and checks supported BeamJQ filters"
  @moduledoc """
  Runs the unchanged upstream language fixtures and additional filter cases.

      mix beamjq.compat --source .compat/source --jq .compat/jq

  The fixture source and executable default to the paths above.
  Pass --strict-upstream to report every outstanding fixture failure.
  """

  @impl Mix.Task
  def run(args) do
    {options, positional} =
      OptionParser.parse!(args, strict: [source: :string, jq: :string, strict_upstream: :boolean])

    if positional != [], do: Mix.raise("unexpected arguments: #{Enum.join(positional, " ")}")

    Mix.Task.run("compile")

    reference =
      Reference.open!(options[:jq] || ".compat/jq", options[:source] || ".compat/source")

    Mix.shell().info("Reference baseline for #{Reference.version()}")

    fixtures = Fixtures.load!(reference.source)

    fixture_suites =
      Enum.map(fixtures, fn suite -> {suite.name, Reference.fixtures(reference, suite)} end)

    evaluator_suites =
      Upstream.results(fixtures, options[:strict_upstream] || false, evaluator_options(reference))

    suites = fixture_suites ++ evaluator_suites ++ supplemental_suites(reference)

    if Report.print(suites, Mix.shell(), show_skips: false) == :error,
      do: Mix.raise("jq compatibility checks failed")
  end

  defp supplemental_suites(reference) do
    tests = run_supplemental(reference)

    reference_results =
      Enum.map(tests, fn {test, actual} -> {test.name, Supplemental.result(test, actual)} end)

    evaluator_results =
      for {%{evaluator?: true} = test, actual} <- tests do
        {test.name, Supplemental.evaluator_result(test, actual, evaluator_options(reference))}
      end

    [
      {"Supplemental filter cases", reference_results},
      {"BeamJQ compared with #{Reference.version()}", evaluator_results}
    ]
  end

  defp evaluator_options(reference),
    do: [module_paths: [Path.join(reference.source, "tests/modules")]]

  defp run_supplemental(reference) do
    name = "beamjq-#{System.pid()}-#{System.unique_integer([:positive])}"
    directory = Path.join(System.tmp_dir!(), name)
    File.mkdir!(directory)

    try do
      Enum.map(Supplemental.cases(), fn test ->
        {test, Reference.supplemental(reference, test, directory)}
      end)
    after
      File.rm_rf!(directory)
    end
  end
end
