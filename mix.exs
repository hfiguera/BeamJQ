defmodule BeamJQ.MixProject do
  use Mix.Project

  alias BeamJQ.Test.OTPLists

  @version "0.2.2"
  @source_url "https://github.com/hfiguera/BeamJQ"

  def project do
    [
      app: :beamjq,
      aliases: [test: &test/1],
      name: "BeamJQ",
      version: @version,
      source_url: @source_url,
      description:
        "Run jq filters in pure Elixir. Query and transform JSON, maps, lists, and lazy streams " <>
          "without native bindings or external processes.",
      package: [
        licenses: ["MIT"],
        links: %{
          "GitHub" => @source_url,
          "Changelog" => "#{@source_url}/blob/v#{@version}/CHANGELOG.md",
          "jq 1.8 manual" => "https://jqlang.org/manual/v1.8/"
        },
        files: ~w(
          lib mix.exs .formatter.exs .tool-versions
          README.md LICENSE CHANGELOG.md CONTRIBUTING.md SECURITY.md
          docs/*.md bench/README.md
        )
      ],
      docs: [
        main: "BeamJQ",
        source_ref: "v#{@version}",
        extras: ["CHANGELOG.md"],
        filter_modules: ~r/^Elixir\.BeamJQ(\.|$)/
      ],
      elixir: "~> 1.18",
      elixirc_paths: elixirc_paths(Mix.env()),
      dialyzer: [plt_add_apps: [:mix]],
      deps: deps()
    ]
  end

  # Several Lynx groups translate :lists itself, so a stripped OTP needs
  # matching debug information on the code path before the test VM starts.
  defp test(args) do
    case :beam_lib.chunks(:code.which(:lists), [:abstract_code]) do
      {:ok, {:lists, [abstract_code: :no_abstract_code]}} ->
        Code.require_file("mix/otp_lists.exs", __DIR__)
        OTPLists.run(args)

      _ ->
        Mix.Task.run("test", args)
    end
  end

  defp elixirc_paths(env) when env in [:dev, :test], do: ["lib", "compat"]
  defp elixirc_paths(_env), do: ["lib"]

  defp deps do
    [
      {:credo, "~> 1.7", only: [:dev, :test], runtime: false},
      {:ex_dna, "~> 1.5", only: [:dev, :test], runtime: false},
      {:credence, "~> 0.8.1", only: [:dev, :test], runtime: false},
      {:dialyxir, "~> 1.4", only: [:dev, :test], runtime: false},
      {:ex_doc, "~> 0.40.0", only: :dev, runtime: false},
      {:lynx, "0.4.0", only: :test}
    ]
  end
end
