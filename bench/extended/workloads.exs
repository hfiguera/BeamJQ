defmodule BeamJQ.Bench.Workloads do
  @moduledoc false

  def all do
    [
      {"orders.group", "group_by(.region)"},
      {"orders.unique", "unique_by(.region)"},
      {"orders.optional", "sort_by(.priority)"},
      {"orders.sort", "sort_by(.region)"},
      {"subtract.overlap", ".a - .b"},
      {"subtract.duplicates", ".a - .b"},
      {"regex.ids", ~S'map(test("^sku-[0-9]+$"))'},
      {"regex.contains", ~S'map(test("warning"))'},
      {"regex.general", ~S'map(test("^(app|db)-[0-9]+: (ok|error)$"; "i"))'}
    ]
  end

  def fixture("orders.optional", n) do
    rows =
      for i <- 1..n do
        if rem(i, 8) == 0, do: %{"id" => i}, else: %{"id" => i, "priority" => rem(i, 17)}
      end

    {rows, Enum.sort_by(rows, &Map.get(&1, "priority", -1))}
  end

  def fixture("orders." <> operation, n) do
    rows = for i <- 1..n, do: %{"region" => "r#{rem(i * 73, 127)}", "id" => i}
    sorted = Enum.sort_by(rows, & &1["region"])

    result =
      case operation do
        "sort" -> sorted
        "unique" -> Enum.uniq_by(sorted, & &1["region"])
        "group" -> Enum.chunk_by(sorted, & &1["region"])
      end

    {rows, result}
  end

  def fixture("subtract.overlap", n) do
    left = for i <- 1..n, do: "id-#{i}"
    right = for i <- 1..n, do: "id-#{i * 2}"
    {%{"a" => left, "b" => right}, Enum.take_every(left, 2)}
  end

  def fixture("subtract.duplicates", n) do
    left = for i <- 1..n, do: rem(i, 100)
    right = for i <- 1..n, do: rem(i, 50)
    {%{"a" => left, "b" => right}, Enum.filter(left, &(&1 >= 50))}
  end

  def fixture("regex.ids", n) do
    for i <- 1..n do
      case rem(i, 4) do
        0 -> {"sku-#{i}", true}
        1 -> {"item-#{i}", false}
        2 -> {"sku-#{i}x", false}
        3 -> {"sku-#{i}00", true}
      end
    end
    |> Enum.unzip()
  end

  def fixture("regex.contains", n) do
    for i <- 1..n do
      if rem(i, 3) == 0, do: {"⚠ warning #{i}", true}, else: {"info #{i} ✓", false}
    end
    |> Enum.unzip()
  end

  def fixture("regex.general", n) do
    for i <- 1..n do
      case rem(i, 3) do
        0 -> {"APP-#{i}: ok", true}
        1 -> {"db-#{i}: Error", true}
        2 -> {"db-#{i}: busy", false}
      end
    end
    |> Enum.unzip()
  end

  def prepare({name, source}, n) do
    {input, expected} = fixture(name, n)
    {:ok, program} = BeamJQ.compile(source)
    run = fn -> Enum.to_list(BeamJQ.stream(program, [input])) end

    verify = fn output ->
      unless output === [expected], do: raise("unexpected output for #{name}")
    end

    {run, verify}
  end
end
