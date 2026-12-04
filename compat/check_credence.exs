paths = Path.wildcard("{lib,compat}/**/*.ex")

issues =
  Enum.flat_map(paths, fn path ->
    %{issues: issues} = path |> File.read!() |> Credence.analyze()
    Enum.map(issues, &{path, &1})
  end)

Enum.each(issues, fn {path, issue} ->
  line = Map.get(issue.meta, :line, 1)
  Mix.shell().error("#{path}:#{line}: #{inspect(issue.rule)}: #{issue.message}")
end)

if issues == [] do
  Mix.shell().info("Credence found no issues in #{length(paths)} files")
else
  Mix.raise("Credence found #{length(issues)} issues")
end
