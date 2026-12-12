defmodule BeamJQ.ProjectionTest do
  use ExUnit.Case, async: true

  alias BeamJQ.{Number, Object}

  test "public constructors convert nested results and keep duplicate and error semantics" do
    rows = [%{"n" => 2, "k" => "a"}, nil, %{}, %{"n" => false}]
    wide = Enum.map_join(1..40, ",", &"f#{&1}: .n")

    for body <- [
          "{}",
          "{n}",
          "{x: .n, x: .k}",
          "{a: {n}, b: .k, a: .n}",
          "select(.n) | {n, m: (.n * .n)}",
          "{#{wide}}",
          "{x: (.n / 0), x: 1}"
        ],
        filter <- [
          "map(#{body})",
          "map_values(#{body})",
          "[.items[] | #{body}]",
          ".items |= map(#{body})"
        ] do
      inputs = [rows, %{"items" => rows, "sibling" => 0}, [], nil, [3], %{"items" => %{}}]
      assert run(filter, inputs) === run("(#{filter}) | .", inputs), filter
    end
  end

  test "row projections agree with the ordinary collector for values and errors" do
    values = [nil, false, true, 0, -1, 1.5, "a", [], [1], %{}, %{"n" => 1}, %{"n" => %{"v" => 3}}]
    arrays = [[], values] ++ for a <- values, b <- values, do: [a, b]

    for body <- [
          ".",
          "null",
          ".n",
          ".n.v",
          ".n + .v",
          "{n, v: .n.v, n: .v}",
          "if .n then .n.v else . end",
          "select(.n) | {n, v: (.n | not)}",
          ~S'test("^a")',
          ~S'test("[")',
          ". + 1",
          ". / 0",
          ". == 1",
          ".n = 2",
          ".n += 1",
          ".n |= .",
          ".n |= .v",
          ".n |= (.v *= 2)",
          ".n |= (. / 0)"
        ] do
      # The comma forces general collection without changing the input sequence.
      assert run("map(#{body})", arrays) === run("map((., empty) | (#{body}))", arrays), body
    end
  end

  test "selected records preserve truthiness, field order and error priority" do
    rows = for v <- [false, nil, 0, "", [], %{}], do: %{"flag" => v, "id" => v}
    inputs = [%{"items" => rows}, %{"items" => %{"a" => hd(rows)}}, %{}, false]
    body = "select(.flag) | select(.id != 0) | {z: .id, a: {id}, z: .flag}"

    assert run("[.items[] | #{body}]", inputs) ===
             run("[.items[] | (., empty) | #{body}]", inputs)

    assert run("[.items[] | #{body}] | map(keys_unsorted)", [hd(inputs)]) ==
             [[["z", "a"], ["z", "a"], ["z", "a"]]]

    assert run("try map({x: (.left + .right), x: 0}) catch .", [[%{}, 3]]) ==
             [~s'Cannot index number with string ("right")']

    assert run("map(select(.flag) | {x: (1 / 0)})", [[hd(rows)]]) == [[]]
  end

  test "row selection keeps effects, multiple results and update deletions on the evaluator" do
    rows = [%{"id" => 1}, %{}, %{"id" => 2}]

    assert run("map(select(.id) | {id, x: input}), [inputs]", [rows, 4, 5, 6]) ==
             [[%{"id" => 1, "x" => 4}, %{"id" => 2, "x" => 5}], [6]]

    assert run("map_values(select(.id))", [rows]) == [[hd(rows), List.last(rows)]]

    assert run("map(select(.id) | {x: (.id, empty, .id)})", [rows]) ==
             [[%{"x" => 1}, %{"x" => 1}, %{"x" => 2}, %{"x" => 2}]]
  end

  test "field access fails before running the update and partial arrays are discarded" do
    assert run("try map(.n /= 0) catch .", [[3]]) ==
             ["Cannot index number with string (\"n\")"]

    assert run("try map(.n += 1) catch .", [[%{"n" => 1}, false, 3]]) ==
             ["Cannot index boolean with string (\"n\")"]

    assert run("(try (.n |= input) catch .), [inputs]", [false, 4, 5]) ==
             ["Cannot index boolean with string (\"n\")", [4, 5]]
  end

  test "field updates preserve first-result, deletion and shared input semantics" do
    for edit <- [
          "|= (input, input)",
          "|= empty",
          "|= (., error(0))",
          "+= (input, input)",
          "= inputs"
        ] do
      inputs = [%{"n" => 2, "z" => 1}, 3, 4, 5]

      assert run("(.n #{edit}), [inputs]", inputs) ===
               run("((.n | .) #{edit}), [inputs]", inputs)
    end

    assert run("map(.n |= empty)", [[%{"n" => 1}, %{"n" => 2, "z" => 3}]]) == [[%{}, %{"z" => 3}]]
    assert run("map(.n //= 3)", [[%{"n" => false}, %{"n" => 0}]]) == [[%{"n" => 3}, %{"n" => 0}]]
  end

  test "updated fields retain prior order and new fields append to raw and constructed objects" do
    for n <- [1, 4, 31, 32, 33, 64, 257] do
      map = Map.new(1..n, fn i -> {"k#{i}", i} end)
      keys = Enum.map(map, &elem(&1, 0))
      assert Object.keys(Object.from_map(map)) === keys
      assert run("keys_unsorted", [map]) === [keys]
      assert run("tojson", [map]) === [JSON.encode!(map)]

      assert run("to_entries", [map]) === [
               Enum.map(map, fn {k, v} -> %{"key" => k, "value" => v} end)
             ]

      assert run("map(.k1 += 2) | map(.extra = true) | map(keys_unsorted)", [[map]]) ===
               [[keys ++ ["extra"]]]
    end

    assert run("[{z:1, n:3, a:0}, null] | map(.n += 1) | map(keys_unsorted)", [nil]) ==
             [[["z", "n", "a"], ["n"]]]
  end

  test "finite arithmetic computes overflow signs and retains the sign of underflow" do
    big = 1.0e308

    for {op, left, right, expected} <- [
          {:add, -big, -big, :negative_infinity},
          {:subtract, big, -big, :positive_infinity},
          {:multiply, -big, 2, :negative_infinity},
          {:multiply, -big, -2, :positive_infinity},
          {:divide, big, -0.1, :negative_infinity},
          {:divide, -big, -0.1, :positive_infinity}
        ] do
      assert Number.binary(op, left, right) == {:ok, {:number, expected}}
    end

    assert {:ok, {:number, zero}} = Number.binary(:multiply, -1.0e-300, 1.0e-300)
    assert zero == 0.0 and Number.negative?(zero)
    assert Number.binary(:divide, 1, -0.0) == {:error, :zero_divisor}
  end

  test "prepared operands agree with ordinary evaluation for numeric and overloaded operators" do
    values = [nil, false, 0, -0.0, 2.5, 9_007_199_254_740_993, 1.0e308, "x", [], %{}]
    inputs = [[], values] ++ Enum.map(values, &[&1])

    for operator <- ~w(+ - * / % == <),
        literal <- ~w(0.000 0.75 2 1.234567890123456789 9007199254740993 1e400 1e-400) do
      body = ". #{operator} #{literal}"
      assert run("map(#{body})", inputs) === run("map((., empty) | (#{body}))", inputs), body
    end

    assert run("map(.v + 9007199254740993) | map(tostring)", [[%{}, %{"v" => 1}]]) ==
             [["9007199254740993", "9007199254740992"]]

    assert run("try map_values(. / 0.000) catch .", [[1, 2]]) ==
             ["number (1) and number (0.000) cannot be divided because the divisor is zero"]
  end

  defp run(source, inputs) do
    {:ok, program} = BeamJQ.compile(source)
    Enum.to_list(BeamJQ.stream(program, inputs, on_error: :emit))
  end
end
