defmodule BeamJQ.CollectionFastPathsTest do
  use ExUnit.Case, async: true

  alias BeamJQ.{ArrayDifference, Comparison, Decimal, Object, Program, Resolver}

  test "subtraction checks both bounds, holes, repeated keys and late numeric coercion" do
    exclusions = [7, 2, 4, 7, 2]

    for left <- [[0, 8, 1, 9], [0, 2, 7, 8, 3, 3], [0, 8, 2.0], [2, 3, {:number, 7.0}]],
        right <- [exclusions, Enum.reverse(exclusions), exclusions ++ [{:number, 3.0}]] do
      expected = Enum.reject(left, fn x -> Enum.any?(right, &Comparison.equal_bounded(x, &1)) end)
      assert ArrayDifference.run(left, right) === {:ok, {:array, expected}}
    end
  end

  test "subtraction matches ordered pairwise jq equality across numeric representations" do
    literals =
      for text <- ~w(-0.0 1.00 0.1 1e-400 1e400 9007199254740993 1.234567890123456789) do
        {:ok, value} = Decimal.parse(text)
        value
      end

    computed =
      for n <- [
            0.0,
            -0.0,
            1,
            0.1,
            9_007_199_254_740_992.0,
            :nan,
            :positive_infinity,
            :negative_infinity
          ],
          do: {:number, n}

    plain = [false, true, nil, "1", "ß", 0, 1, 9_007_199_254_740_993]

    mixed =
      plain ++
        literals ++
        computed ++
        [1.0, -0.0, 0.1, [], [1], {:array, [1.0]}, %{"k" => 1}, Object.from_map(%{"k" => 1.0})]

    for values <- [plain, mixed], a <- values, b <- values do
      right = [a, b]
      left = values ++ [a, b, a]

      expected =
        Enum.reject(left, fn value ->
          Enum.any?(right, &Comparison.equal_bounded(value, &1))
        end)

      assert ArrayDifference.run(left, right) === {:ok, {:array, expected}}
    end
  end

  test "matching a shared container stops before a later depth error" do
    deep = Enum.reduce(1..10_001, 0, fn _, acc -> [acc] end)
    other = Enum.reduce(1..10_001, 1, fn _, acc -> [acc] end)
    assert ArrayDifference.run([deep, "ok"], [deep, false, other]) == {:ok, {:array, ["ok"]}}

    assert ArrayDifference.run([deep, "ok"], [other, false, deep]) ==
             {:error, BeamJQ.RuntimeError.equality_too_deep()}
  end

  test "add agrees with the general reduce for nulls, arrays, scalars and errors" do
    terms = [nil, [], [nil], [[1, 2], 3], [false], false, 1, 0.125, "a", %{"a" => 1}]

    inputs =
      [[], [nil], [[], nil], [nil, [1]]] ++
        for a <- terms, b <- terms, c <- terms, do: [a, b, c]

    # A pipe after the variable keeps this expression on the general reduce path.
    general = "reduce .[] as $v (null; . + ($v | .))"
    assert evaluate("add", inputs) === evaluate(general, inputs)
    assert evaluate("add(.[])", inputs) === evaluate(general, inputs)
  end

  test "nested and interrupted generators preserve scope, errors, and unread inputs" do
    assert evaluate("add(.[] | add)", [[[[1], [2]], [[3], [4]]]]) == [[1, 2, 3, 4]]
    assert evaluate("add(([], [1], (try error(2) catch [.]), [3]))", [nil]) == [[1, 2, 3]]

    assert evaluate(
             ~S'(try add((input,input,error("stop"),input)) catch .), [inputs]',
             [nil, [1], [2], [3]]
           ) == ["stop", [[3]]]

    assert evaluate("([nan] as $a | add(($a, null)) == $a)", [nil]) == [true]
    assert evaluate("add((input, input, halt)), 99", [nil, [1], [2], [3]]) == []
  end

  test "to_entries agrees with the original binding and lookup on Elixir values" do
    inputs = [[], [1, nil, false, [1, 2]], %{}, Map.new(1..75, &{to_string(&1), &1}), nil, 1, "x"]
    {:ok, fallback} = Program.from_resolution({:ok, Resolver.to_entries_filter(make_ref())})
    assert evaluate("to_entries", inputs) === results(fallback, inputs)
  end

  test "entries handle ordered objects, computed array keys and tracked paths" do
    assert evaluate("{z:0,a:1,m:null} | to_entries | map([.key,.value,keys_unsorted])", [nil]) ==
             [
               [
                 ["z", 0, ["key", "value"]],
                 ["a", 1, ["key", "value"]],
                 ["m", nil, ["key", "value"]]
               ]
             ]

    assert evaluate("[[1],null,3] | to_entries | map(.key + 1)", [nil]) === [[1.0, 2.0, 3.0]]

    assert evaluate("try path(to_entries) catch .", [[1], []]) ==
             [
               ~S'Invalid path expression with result [{"key":0,"value":1}]',
               "Invalid path expression with result []"
             ]
  end

  test "direct entry output leaves internal events ordered and handles subsequent inputs" do
    {:ok, program} = BeamJQ.compile("to_entries")
    value = %{"nested" => [false, nil, %{"a" => 1}]}

    assert [[%{"key" => 0, "value" => ^value}], {:error, %BeamJQ.RuntimeError{}}, []] =
             results(program, [[value], nil, %{}])

    assert [
             {:value,
              {:array,
               [
                 %Object{
                   fields: %{"key" => {:number, 0}, "value" => ^value},
                   reverse_keys: ["value", "key"]
                 }
               ]}}
           ] =
             Enum.to_list(BeamJQ.Evaluator.events(program, [[value]], false, []))

    assert [{:error, %BeamJQ.RuntimeError{}}] =
             Enum.to_list(BeamJQ.stream(program, [[value]], null_input: true, on_error: :emit))
  end

  defp evaluate(filter, inputs) do
    {:ok, program} = BeamJQ.compile(filter)
    results(program, inputs)
  end

  defp results(program, inputs), do: Enum.to_list(BeamJQ.stream(program, inputs, on_error: :emit))
end
