defmodule BeamJQ.ArrayIndexTest do
  use ExUnit.Case, async: true

  alias BeamJQ.{Decimal, Path}
  alias BeamJQ.Evaluator.ArrayIndex

  test "both array representations agree with Path.access before and after indexing" do
    decimals =
      for text <- ~w(-0.8 -32.90 32.9 63.99999999999999999 1e400 -1e400 1e-400) do
        {:ok, decimal} = Decimal.parse(text)
        decimal
      end

    special =
      for n <- [:nan, :negative_infinity, :positive_infinity, 32.7, -42.9], do: {:number, n}

    for size <- [0, 1, 31, 32, 33, 63, 64, 65, 129, 1025] do
      items = for i <- 1..size//1, do: [i, nil, false, %{"id" => i}]

      keys =
        [32, -1, 64, -size, -size - 1, 99.7, -0.5, -33.9, 9_999_999_999] ++ decimals ++ special

      shuffled = for i <- 0..(size + 2), do: rem(i * 71, size + 3)

      for array <- [items, {:array, items}] do
        Enum.reduce(keys ++ shuffled ++ Enum.reverse(shuffled) ++ keys, %{}, fn key, state ->
          {:ok, expected} = Path.access(array, key)
          {actual, next} = ArrayIndex.read(array, key, state)
          assert actual === expected
          next
        end)
      end
    end
  end

  test "short reads stay direct and repeated reads only index the requested prefix" do
    items = Enum.to_list(0..9999)
    assert ArrayIndex.read(items, 31, %{}) == {31, %{}}
    {_, first} = ArrayIndex.read(items, -1, %{})
    {_, second} = ArrayIndex.read(items, -2, first)
    assert {65, %{array_index: {_, {nil, blocks}}} = third} = ArrayIndex.read(items, 65, second)
    assert map_size(blocks) == 2
    assert {32, ^third} = ArrayIndex.read(items, 32, third)
    assert {nil, exhausted} = ArrayIndex.read(items, 2_147_483_647, third)
    assert {nil, ^exhausted} = ArrayIndex.read(items, 2_147_483_647, exhausted)
    assert {0, _} = ArrayIndex.read(items, -10_000, exhausted)
  end

  test "equal arrays keep their own children and an updated array invalidates old positions" do
    items = for i <- 0..100, do: [i]
    other = Enum.map(items, fn [i] -> List.wrap(i) end)
    refute :erts_debug.same(items, other)
    refute :erts_debug.same(Enum.at(items, 70), Enum.at(other, 70))

    {_, state} =
      Enum.reduce(1..3, {nil, %{}}, fn _, {_, state} -> ArrayIndex.read(items, 70, state) end)

    {child, _} = ArrayIndex.read(other, 70, state)
    assert :erts_debug.same(child, Enum.at(other, 70))

    assert run("[.[64], .[65], .[66], (.[66] = 0 | .[66]), .[66]]", [items]) ==
             [[[64], [65], [66], 0, [66]]]
  end

  test "full scans agree with iteration on input and constructed arrays" do
    inputs = [[], [nil], [nil, 1, false, [2], %{"x" => 1}], Enum.to_list(0..130)]

    for filter <- [
          "range(0;length) as $i | .[$i]",
          "range(length) as $i | .[$i]?",
          ".[range(length)]",
          ".[range(0;length)]?"
        ] do
      assert run(filter, inputs) === run(".[]", inputs)
      assert run("[.[]] | [#{filter}]", inputs) === inputs
      assert run("first(#{filter})", inputs) === run("first(.[])", inputs)
      assert run("limit(2; #{filter})", inputs) === run("limit(2; .[])", inputs)
    end
  end

  test "partial ranges, distinct bindings and tracked paths keep their original selectors" do
    assert run("[range(1;length) as $i | .[$i]]", [[10, 20, 30]]) == [[20, 30]]
    assert run("[1 as $j | range(length) as $i | .[$j]]", [[10, 20, 30]]) == [[20, 20, 20]]
    assert run("[path(.[range(0;length)])]", [[10, 20, 30]]) == [[[0], [1], [2]]]
    assert run("[.[range(length)]]", [nil, 0]) == [[], []]
    assert run("[.[range(length)]?]", ["abc", %{"x" => 1}]) == [[], []]
    assert run("try .[range(length)] catch .", ["x"]) == ["Cannot index string with number (0)"]
  end

  test "nested collectors preserve lookup order, errors and unread inputs" do
    items = Enum.to_list(0..100)
    filter = "[limit(4; .[inputs])], [inputs]"
    assert run(filter, [items, 97, 33, 79, -65, 19]) == [[97, 33, 79, 36], [19]]
    assert run(~S'[.[64,80,90,"bad",32]?]', [items]) == [[64, 80, 90, 32]]
    assert run(~S'try .[64,80,90,error("stop"),32] catch .', [items]) == [64, 80, 90, "stop"]

    assert run("[.[64], .[65], .[66]]", [items, Enum.reverse(items)]) ==
             [[64, 65, 66], [36, 35, 34]]
  end

  defp run(filter, inputs) do
    {:ok, program} = BeamJQ.compile(filter)
    Enum.to_list(BeamJQ.stream(program, inputs))
  end
end
