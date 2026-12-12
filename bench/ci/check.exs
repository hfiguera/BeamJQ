Code.require_file("regression.exs", __DIR__)
[directory] = System.argv()

failures =
  for suite <- ["core", "extended"], reduce: [] do
    acc ->
      reports =
        for label <- ~w(before1 after1 before2 after2) do
          Path.join(directory, "#{suite}-#{label}.json") |> File.read!() |> JSON.decode!()
        end

      filename = if suite == "core", do: "m18.json", else: "m18-extended.json"
      reference = Path.join([__DIR__, "../baselines", filename]) |> File.read!() |> JSON.decode!()
      BeamJQ.Bench.Regression.coverage!(hd(reports), reference)
      IO.puts("Checked #{length(hd(reports)["results"])} #{suite} cases in both orders")
      acc ++ BeamJQ.Bench.Regression.check(reports)
  end

if failures != [] do
  Enum.each(failures, &IO.puts(:stderr, &1))
  System.halt(1)
end
