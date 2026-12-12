Code.require_file("suite.exs", __DIR__)
alias BeamJQ.Bench.{Runner, Stress}

unless Mix.env() == :prod, do: Mix.raise("Run the stress suite with MIX_ENV=prod")
[output] = System.argv()
if File.exists?(output), do: Mix.raise("Output already exists at #{output}")
report = Stress.run()
File.mkdir_p!(Path.dirname(output))
File.write!(output, Runner.encode(report), [:exclusive])

for row <- report.results do
  IO.puts("#{row.name} completed #{row.completed}, growth in bytes #{inspect(row.growth_bytes)}")
end

Stress.check!(report)
