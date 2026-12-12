defmodule BeamJQ.Bench.Scenarios do
  @moduledoc "Deterministic inputs and independent expectations for the public API."

  @orders "[.items[] | select(.active) | {id, total: (.price * .qty)}]"
  @update ".items[].count += 1"
  @map_update ".items |= map(.count += 1)"

  def all do
    [
      {"compile.orders", :compile, @orders},
      {"navigation.last", :evaluate, ".[-1].id"},
      {"navigation.indexed", :evaluate, "[range(0; length) as $i | .[$i]]"},
      {"arithmetic.map", :evaluate, "map(. + 1)"},
      {"arithmetic.add", :evaluate, "add"},
      {"assignments.values", :evaluate, "map_values(. + 1)"},
      {"assignments.nested", :evaluate, @update},
      {"assignments.mapped", :evaluate, @map_update},
      {"collections.entries", :evaluate, "to_entries"},
      {"collections.concat", :evaluate, "add"},
      {"collections.subtract", :evaluate, ".a - .b"},
      {"collections.sort", :evaluate, "sort_by(.count)"},
      {"regex.literal", :evaluate, ~s|map(test("^foo[0-9]+$"))|},
      {"streaming.first", :first, ".id"},
      {"streaming.all", :evaluate, ".id"},
      {"streaming.inputs", :evaluate, "., inputs"},
      {"records.orders", :evaluate, @orders},
      {"json.beamjq", :json, @orders},
      {"json.jq", :jq, @orders}
    ]
  end

  # Each fixture returns an enumerable of inputs and the ordered list of outputs.
  def fixture("navigation.last", n), do: {[rows(n)], [n]}

  def fixture("navigation.indexed", n) do
    values = Enum.to_list(1..n)
    {[values], [values]}
  end

  def fixture("arithmetic.add", n) do
    sum = if n == 1, do: 1, else: n * (n + 1) / 2
    {[Enum.to_list(1..n)], [sum]}
  end

  def fixture(name, n) when name in ["arithmetic.map", "assignments.values"] do
    {[Enum.to_list(1..n)], [Enum.map(1..n, &(&1 + 1.0))]}
  end

  def fixture(name, n) when name in ["assignments.nested", "assignments.mapped"] do
    items = rows(n)
    updated = Enum.map(items, &Map.update!(&1, "count", fn v -> v + 1.0 end))
    {[%{"items" => items}], [%{"items" => updated}]}
  end

  def fixture("collections.entries", n) do
    entries = for i <- 1..n, do: %{"key" => i - 1, "value" => i}
    {[Enum.to_list(1..n)], [entries]}
  end

  def fixture("collections.concat", n), do: {[Enum.map(1..n, &[&1])], [Enum.to_list(1..n)]}

  def fixture("collections.subtract", n) do
    left = Enum.map(1..n, &Integer.to_string/1)
    right = Enum.map(left, &("b" <> &1))
    {[%{"a" => left, "b" => right}], [left]}
  end

  def fixture("collections.sort", n) do
    items = rows(n)
    {[items], [Enum.sort_by(items, & &1["count"])]}
  end

  def fixture("regex.literal", n) do
    {[List.duplicate("foo123", n)], [List.duplicate(true, n)]}
  end

  def fixture("streaming.first", n), do: {rows(n), [1]}
  def fixture("streaming.all", n), do: {rows(n), Enum.to_list(1..n)}
  def fixture("streaming.inputs", n), do: {1..n, Enum.to_list(1..n)}

  def fixture(name, n)
      when name in ["records.orders", "compile.orders", "json.beamjq", "json.jq"] do
    items =
      for i <- 1..n do
        %{
          "id" => i,
          "active" => rem(i, 3) != 0,
          "price" => 10 + rem(i, 97),
          "qty" => 1 + rem(i, 5)
        }
      end

    expected =
      for item <- items, item["active"] do
        %{"id" => item["id"], "total" => item["price"] * item["qty"] * 1.0}
      end

    {[%{"items" => items}], [expected]}
  end

  defp rows(n) do
    for i <- 1..n, do: %{"id" => i, "count" => rem(i * 37, 101), "active" => rem(i, 2) == 0}
  end

  def prepare({name, kind, source}, size, directory, jq, suite \\ __MODULE__) do
    {inputs, expected} = suite.fixture(name, size || 8)
    {run, check} = operation(kind, source, inputs, directory, jq)

    verify = fn result ->
      actual = check.(result)
      # JSON numbers have no integer/float distinction. Preserve it for API checks.
      valid = if kind == :jq, do: actual == expected, else: actual === expected
      unless valid, do: raise("unexpected output for #{name} at size #{size || "fixed"}")
    end

    {run, verify}
  end

  defp operation(:compile, source, inputs, _, _) do
    {fn -> BeamJQ.compile(source) end,
     fn {:ok, program} -> Enum.to_list(BeamJQ.stream(program, inputs)) end}
  end

  defp operation(kind, source, inputs, _, _) when kind in [:evaluate, :first] do
    {:ok, program} = BeamJQ.compile(source)

    run = fn ->
      results = BeamJQ.stream(program, inputs)
      if kind == :first, do: Enum.take(results, 1), else: Enum.to_list(results)
    end

    {run, &Function.identity/1}
  end

  defp operation(kind, source, [document], directory, jq) when kind in [:json, :jq] do
    path = Path.join(directory, "orders.json")
    File.write!(path, [JSON.encode!(document), "\n"])
    {json_run(kind, source, path, jq), fn json -> [JSON.decode!(json)] end}
  end

  defp json_run(:json, source, path, _) do
    fn ->
      {:ok, program} = BeamJQ.compile(source)
      input = path |> File.read!() |> JSON.decode!()
      [output] = Enum.to_list(BeamJQ.stream(program, [input]))
      JSON.encode!(output) <> "\n"
    end
  end

  defp json_run(:jq, source, path, executable) do
    fn ->
      {json, 0} = System.cmd(executable, ["-Mc", "--", source, path])
      json
    end
  end
end
