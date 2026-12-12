defmodule BeamJQ.MixProject do
  use Mix.Project

  def project do
    [
      app: :beamjq,
      name: "BeamJQ",
      version: "0.1.0",
      description:
        "Run jq filters in pure Elixir. Query and transform JSON, maps, lists, and lazy streams " <>
          "without native bindings or external processes.",
      package: [
        licenses: ["MIT"],
        links: %{"jq 1.8 manual" => "https://jqlang.org/manual/v1.8/"},
        files:
          ~w(lib mix.exs .formatter.exs .tool-versions README.md LICENSE docs/*.md bench/README.md)
      ],
      docs: [main: "BeamJQ", filter_modules: ~r/^Elixir\.BeamJQ(\.|$)/],
      elixir: "~> 1.20.5",
      elixirc_paths: elixirc_paths(Mix.env()),
      dialyzer: [plt_add_apps: [:mix]],
      deps: deps()
    ]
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
      {:lynx, "0.2.0", only: :test}
    ]
  end
end
