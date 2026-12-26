defmodule BeamJQ.ObjectTransformTest do
  use ExUnit.Case, async: true

  test "both merges retain existing positions and to_entries exposes the nested difference" do
    filter = """
    {z:null, a:{z:1, b:2}, keep:false} as $l |
    {a:{b:null, c:3}, z:[4], new:null} as $r |
    (($l + $r), ($l * $r)) |
    [keys_unsorted, (.a | to_entries | map([.key, .value])), .z, .keep, has("new")]
    """

    keys = ["z", "a", "keep", "new"]

    assert run(filter, [nil]) == [
             [keys, [["b", nil], ["c", 3]], [4], false, true],
             [keys, [["z", 1], ["b", nil], ["c", 3]], [4], false, true]
           ]
  end

  test "only colliding objects consume the merge depth budget" do
    at_limit = Enum.reduce(1..10_000, %{}, fn _, child -> %{"k" => child} end)
    deeper = %{"k" => at_limit}

    filter = """
    (try (. * . | type) catch .),
    (. + . | type),
    (. * {k:null} | .k),
    ({} * . | type)
    """

    assert run(filter, [at_limit, deeper]) == [
             "object",
             "object",
             nil,
             "object",
             "Object merge too deep",
             "object",
             nil,
             "object"
           ]
  end

  test "nested ordering checks sorted keys and stops before an unreachable depth error" do
    deep = Enum.reduce(1..10_000, nil, fn _, child -> [child] end)

    filter = """
    . as $deep |
    [{z:$deep, a:[{k:false}]}] as $left |
    (try ($left < [{a:[{k:true}], z:$deep}]) catch .),
    (try ($left < [{a:[{k:false}], z:$deep}]) catch .),
    (try ($left < [{z:$deep, b:null}]) catch .)
    """

    assert run(filter, [deep]) == [true, "Comparison too deep", true]
  end

  test "a native map and an ordered object compare their nested values after a key tie" do
    filter = ~S'. < [{z:0, a:[{v:2}]}]'

    assert run(filter, [[%{"a" => [%{"v" => 1}], "z" => 9}], [%{"z" => 0, "a" => [%{"v" => 2}]}]]) ==
             [true, false]
  end

  defp run(filter, inputs) do
    {:ok, program} = BeamJQ.compile(filter)
    Enum.to_list(BeamJQ.stream(program, inputs, on_error: :emit))
  end
end
