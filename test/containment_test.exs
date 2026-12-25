defmodule BeamJQ.ContainmentTest do
  use ExUnit.Case, async: true

  test "inside compares every emitted container against the original pattern" do
    pattern = %{"tags" => ["blue", "blue"]}
    filter = ~S'inside(({"tags":["dark blue"]}, {"tags":["green"]}, .))'
    assert run(filter, [pattern]) == [true, false, true]
  end

  test "opposite booleans miss when nested and report operands in comparison order at the root" do
    filter =
      ~S'[contains([true]), inside([true]), (.[] | (try contains(true) catch .), (try inside(true) catch .))]'

    assert run(filter, [[false]]) == [
             [
               false,
               false,
               "boolean (false) and boolean (true) cannot have their containment checked",
               "boolean (true) and boolean (false) cannot have their containment checked"
             ]
           ]
  end

  test "a field miss only prevents a depth error if it comes first in the pattern" do
    deep = Enum.reduce(1..10_000, nil, fn _, value -> [value] end)

    filter = """
    . as $deep |
    {nested: $deep} as $container |
    ($container | try contains({missing:null, nested:$deep}) catch .),
    ($container | try contains({nested:$deep, missing:null}) catch .),
    ({missing:null, nested:$deep} | try inside($container) catch .),
    ({nested:$deep, missing:null} | try inside($container) catch .)
    """

    assert run(filter, [deep]) == [
             false,
             "Containment check too deep",
             false,
             "Containment check too deep"
           ]
  end

  defp run(filter, inputs) do
    {:ok, program} = BeamJQ.compile(filter)
    Enum.to_list(BeamJQ.stream(program, inputs, on_error: :emit))
  end
end
