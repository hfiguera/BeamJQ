defmodule BeamJQ.Bench.Workloads do
  @moduledoc false

  def all do
    [
      {"regex.ids", ~S'map(test("^sku-[0-9]+$"))'},
      {"regex.contains", ~S'map(test("warning"))'},
      {"regex.general", ~S'map(test("^(app|db)-[0-9]+: (ok|error)$"; "i"))'}
    ]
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
  end

  def fixture("regex.contains", n) do
    for i <- 1..n do
      if rem(i, 3) == 0, do: {"⚠ warning #{i}", true}, else: {"info #{i} ✓", false}
    end
  end

  def fixture("regex.general", n) do
    for i <- 1..n do
      case rem(i, 3) do
        0 -> {"APP-#{i}: ok", true}
        1 -> {"db-#{i}: Error", true}
        2 -> {"db-#{i}: busy", false}
      end
    end
  end

  def prepare({name, source}, n) do
    {input, expected} = name |> fixture(n) |> Enum.unzip()
    {:ok, program} = BeamJQ.compile(source)
    run = fn -> Enum.to_list(BeamJQ.stream(program, [input])) end

    verify = fn output ->
      unless output === [expected], do: raise("unexpected output for #{name}")
    end

    {run, verify}
  end
end
