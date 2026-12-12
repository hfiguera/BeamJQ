defmodule BeamJQ.Bench.Workloads do
  @moduledoc false

  @alerts "fromjson | select(.status >= 500) | {id, service: .request.service}"
  @totals "[.lines[] | select(.paid) | .amount] | add"

  def all do
    [
      {"json.parse", :evaluate, "fromjson"},
      {"json.serialize", :evaluate, "tojson"},
      {"json.roundtrip", :evaluate, "fromjson | tojson"},
      {"logs.first", :first, @alerts},
      {"logs.all", :evaluate, @alerts},
      {"invoices.totals", :evaluate, @totals},
      {"compile.alerts", :compile, @alerts},
      {"orders.group", :evaluate, "group_by(.region)"},
      {"orders.unique", :evaluate, "unique_by(.region)"},
      {"orders.optional", :evaluate, "sort_by(.priority)"},
      {"orders.sort", :evaluate, "sort_by(.region)"},
      {"subtract.overlap", :evaluate, ".a - .b"},
      {"subtract.duplicates", :evaluate, ".a - .b"},
      {"regex.ids", :evaluate, ~S'map(test("^sku-[0-9]+$"))'},
      {"regex.contains", :evaluate, ~S'map(test("warning"))'},
      {"regex.general", :evaluate, ~S'map(test("^(app|db)-[0-9]+: (ok|error)$"; "i"))'}
    ]
  end

  # Check the complete document, including the exact output bytes. Small
  # plain maps enumerate keys in the same order as these fixed field names.
  def fixture(name, n) when name in ["json.parse", "json.serialize"] do
    rows =
      for i <- 1..n do
        %{"active" => rem(i, 2) == 0, "id" => i, "tags" => ["api-#{rem(i, 7)}", nil]}
      end

    document = JSON.encode!(rows)
    if name == "json.parse", do: {[document], [rows]}, else: {[rows], [document]}
  end

  def fixture("json.roundtrip", n) do
    lines =
      for i <- 1..n do
        ~s|{"z":#{i}.250,"note":"café\\n\\\"#{i}\\\"\\u001f","a":[-0,9007199254740993]}|
      end

    {lines, lines}
  end

  def fixture("compile.alerts", n), do: fixture("logs.all", n)

  def fixture("logs." <> mode, n) do
    lines =
      for i <- 1..n do
        status = if rem(i, 7) == 0, do: 503, else: 200

        JSON.encode!(%{
          "id" => i,
          "status" => status,
          "request" => %{"service" => "api-#{rem(i, 5)}"}
        })
      end

    alerts = for i <- 7..n//7, do: %{"id" => i, "service" => "api-#{rem(i, 5)}"}
    {lines, if(mode == "first", do: Enum.take(alerts, 1), else: alerts)}
  end

  def fixture("invoices.totals", n) do
    invoices =
      for i <- 1..n do
        lines = for j <- 1..5, do: %{"amount" => i * j, "paid" => j != 3}
        %{"lines" => lines}
      end

    {invoices, for(i <- 1..n, do: 12.0 * i)}
  end

  def fixture(name, n) do
    {input, output} = batch(name, n)
    {[input], [output]}
  end

  defp batch("orders.optional", n) do
    rows =
      for i <- 1..n do
        if rem(i, 8) == 0, do: %{"id" => i}, else: %{"id" => i, "priority" => rem(i, 17)}
      end

    {rows, Enum.sort_by(rows, &Map.get(&1, "priority", -1))}
  end

  defp batch("orders." <> operation, n) do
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

  defp batch("subtract.overlap", n) do
    left = for i <- 1..n, do: "id-#{i}"
    right = for i <- 1..n, do: "id-#{i * 2}"
    {%{"a" => left, "b" => right}, Enum.take_every(left, 2)}
  end

  defp batch("subtract.duplicates", n) do
    left = for i <- 1..n, do: rem(i, 100)
    right = for i <- 1..n, do: rem(i, 50)
    {%{"a" => left, "b" => right}, Enum.filter(left, &(&1 >= 50))}
  end

  defp batch("regex.ids", n) do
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

  defp batch("regex.contains", n) do
    for i <- 1..n do
      if rem(i, 3) == 0, do: {"⚠ warning #{i}", true}, else: {"info #{i} ✓", false}
    end
    |> Enum.unzip()
  end

  defp batch("regex.general", n) do
    for i <- 1..n do
      case rem(i, 3) do
        0 -> {"APP-#{i}: ok", true}
        1 -> {"db-#{i}: Error", true}
        2 -> {"db-#{i}: busy", false}
      end
    end
    |> Enum.unzip()
  end
end
