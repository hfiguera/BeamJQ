defmodule BeamJQ.OrderingTest do
  use ExUnit.Case, async: true

  @by ~w(sort_by group_by unique_by min_by max_by)

  test "optional fields sort by jq type and retain stable groups and first occurrences" do
    keys = ["", true, 0, nil, false, 1, -1, 2, false, "", 0, nil, true, -1]
    rows = [%{"id" => 0} | Enum.with_index(keys, fn key, i -> %{"k" => key, "id" => i + 1} end)]

    for op <- ~w(sort_by group_by unique_by),
        input <- [
          rows,
          Enum.reverse(rows),
          [nil | rows],
          rows ++ [%{"k" => 1.0}],
          [%{"k" => []} | rows]
        ] do
      assert run("#{op}(.k)", [input]) === run("#{op}(.k | .)", [input])
    end
  end

  test "direct sorting preserves exact integers and binary order across the type boundary" do
    big = 9_007_199_254_740_992
    input = ["é\0", big + 1, "é", -big, big, "", big + 1, "é"]
    sorted = [-big, big, big + 1, big + 1, "", "é", "é", "é\0"]
    assert run("sort", [input]) === [sorted]
    assert run("unique", [input]) === [Enum.uniq(sorted)]
  end

  test "stable sorting, groups and extrema preserve the right record on ties" do
    keys = [2, "a", 1, "b", "a", 1, "b", 2]
    records = Enum.with_index(keys, fn key, i -> %{"k" => key, "id" => i} end)
    sorted = Enum.map([2, 5, 0, 7, 1, 4, 3, 6], &Enum.at(records, &1))
    groups = Enum.chunk_every(sorted, 2)

    assert run("sort_by(.k)", [records]) === [sorted]
    assert run("group_by(.k)", [records]) === [groups]
    assert run("unique_by(.k)", [records]) === [Enum.map(groups, &hd/1)]
    assert run("min_by(.k), max_by(.k)", [records]) === [hd(sorted), List.last(sorted)]
  end

  test "identity and field projections agree with a general key filter" do
    batches = [
      [],
      [""],
      [nil, false, true, -1, "", %{}, []],
      [1, 1.0, 9_007_199_254_740_993, 9_007_199_254_740_992.0],
      Enum.map(1..513, &rem(&1 * 37, 31)),
      Enum.map(1..513, &Integer.to_string(rem(&1 * 11, 13)))
    ]

    rows = for batch <- batches, do: Enum.with_index(batch, fn k, i -> %{"k" => k, "i" => i} end)
    fields = rows ++ [[%{}, nil, %{"k" => nil}], [%{"k" => 3}, 5], nil, %{"k" => 1}]

    for op <- @by, {key, inputs} <- [{".", batches}, {".k", fields}] do
      assert run("#{op}(#{key})", inputs) === run("#{op}(#{key} | .)", inputs)
    end
  end

  test "field errors precede comparisons and singleton keys retain the depth limit" do
    deep = Enum.reduce(1..10_000, [], fn _, value -> [value] end)
    rows = [%{"k" => deep}, %{"k" => deep}]

    for op <- @by do
      assert ["Comparison too deep", "Cannot index number with string (\"k\")"] =
               run("try (#{op}(.k) | length) catch .", [rows, rows ++ [3]])
    end
  end

  test "a key filter with effects is called once per item in input order" do
    {:ok, program} = BeamJQ.compile("sort_by(debug | input), [inputs]")
    opts = [on_debug: &send(self(), {:seen, &1})]

    assert Enum.to_list(BeamJQ.stream(program, [["a", "b", "c"], 2, 1, 1, 9], opts)) ==
             [["b", "c", "a"], [9]]

    for item <- ["a", "b", "c"] do
      assert_received {:seen, next}
      assert item == next
    end

    refute_received {:seen, _}
  end

  defp run(filter, inputs) do
    {:ok, program} = BeamJQ.compile(filter)
    Enum.to_list(BeamJQ.stream(program, inputs, on_error: :emit))
  end
end
