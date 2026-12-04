defmodule BeamJQ.Compatibility.Report do
  @moduledoc false

  def print(suites, shell) do
    Enum.each(suites, fn {label, results} ->
      shell.info("#{label}  #{summary(results)}")

      Enum.each(results, fn
        {_name, :pass} -> :ok
        {name, {:skip, reason}} -> shell.info("  SKIP #{name}\n    #{reason}")
        {name, {:fail, reason}} -> shell.error("  FAIL #{name}\n#{indent(reason)}")
      end)
    end)

    all_results = Enum.flat_map(suites, &elem(&1, 1))
    shell.info("Total  #{summary(all_results)}")

    if Enum.any?(all_results, &match?({_, {:fail, _}}, &1)), do: :error, else: :ok
  end

  defp summary(results) do
    counts =
      Enum.frequencies_by(results, fn
        {_, :pass} -> :pass
        {_, {status, _reason}} -> status
      end)

    "#{counts[:pass] || 0} passed, #{counts[:fail] || 0} failed, #{counts[:skip] || 0} skipped"
  end

  defp indent(text) do
    text |> String.split("\n") |> Enum.map_join("\n", &("    " <> &1))
  end
end
