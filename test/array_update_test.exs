defmodule BeamJQ.ArrayUpdateTest do
  use ExUnit.Case, async: true

  alias BeamJQ.Evaluator.ArrayUpdate

  test "single-pass updates agree with the general path evaluator for mixed arrays" do
    values = [nil, false, true, -1, 0, 2.5, "é", [1], %{}, %{"n" => 2, "other" => 3}]
    arrays = [[], [nil], values] ++ for a <- values, b <- values, do: [a, b]

    for target <- [".[]", ".items[]", ".[].n", ".items[].n"],
        edit <- [
          "= (false, null)",
          "|= .",
          "|= (. + 9007199254740993)",
          "|= (. / 0.000)",
          "|= {v: (.n * 2)}",
          "|= empty",
          "|= select(.)",
          ~S'|= (.+1, error("unused"))',
          ~S'|= if . == 0 then error({bad: .}) else [.] end',
          "+= (1, 2)",
          "//= 3"
        ] do
      nested = String.starts_with?(target, ".items")
      inputs = if nested, do: Enum.map(arrays, &%{"items" => &1, "keep" => 1}), else: arrays
      fast = compile("#{target} #{edit}")
      # An identity after the selector preserves its path but forces the general loop.
      general = compile("(#{target} | .) #{edit}")
      assert {:array, _, _, _} = plan(fast, hd(inputs))
      assert :fallback = plan(general, hd(inputs))
      assert evaluate(fast, inputs) === evaluate(general, inputs), "#{target} #{edit}"
    end
  end

  test "constructed containers preserve field order and update closures see caller bindings" do
    filter = ~S'5 as $k | {z: 0, items: [{b:2,n:1,a:0},{b:2,a:0}], y:9}
      | .items[].n |= (. + $k) | [keys_unsorted, (.items[] | keys_unsorted), .items]'

    assert evaluate(compile(filter), [nil]) == [
             [
               ["z", "items", "y"],
               ["b", "n", "a"],
               ["b", "a", "n"],
               [%{"b" => 2, "n" => 6, "a" => 0}, %{"b" => 2, "a" => 0, "n" => 5}]
             ]
           ]
  end

  test "final field writes agree with an intermediate result on arrays and fallback inputs" do
    wide = Map.new(1..64, fn i -> {to_string(i), [i]} end)
    rows = [wide, nil, %{"n" => 3, "other" => [%{}]}, %{"n" => false}]
    inputs = [[], rows, [%{}, 1], %{}, %{"x" => hd(rows)}, nil, 3]
    nested = Enum.map(inputs, &%{"items" => &1, "sibling" => wide}) ++ [%{}, nil, false]

    for edit <- ["+= 1", "= null", "|= .", "|= {old: .}", "|= (. / 0)", "|= empty", "|= (1, 2)"],
        {filter, values} <- [
          {"map(.n #{edit})", inputs},
          {"map_values(.n #{edit})", inputs},
          {".[].n #{edit}", inputs},
          {".items[].n #{edit}", nested},
          {"[.items[] | .n #{edit}]", nested},
          {".items |= map(.n #{edit})", nested}
        ] do
      assert evaluate(compile(filter), values) === evaluate(compile("(#{filter}) | ."), values),
             filter
    end
  end

  test "direct updates preserve the original RHS scope, input cursor and ordered events" do
    doc = %{"items" => [%{"n" => 1}, %{}], "v" => 5}

    assert evaluate(compile(".items[].n = .v"), [doc]) ==
             [%{doc | "items" => [%{"n" => 5}, %{"n" => 5}]}]

    assert evaluate(compile(".items[].n |= input"), [doc, 8, 9]) ==
             [%{doc | "items" => [%{"n" => 8}, %{"n" => 9}]}]

    program = compile("map(.n += 1)")

    assert [{:value, {:array, [%BeamJQ.Object{reverse_keys: ["n", "z"]}]}}] =
             Enum.to_list(BeamJQ.Evaluator.events(program, [[%{"z" => 0}]], false, []))
  end

  test "callbacks run once in order and error recovery resumes the shared source" do
    filter =
      ~S'(try (.[] |= (debug | if . == 0 then empty elif . == 3 then error("stop") else (input,input) end)) catch .), [inputs]'

    stream =
      BeamJQ.stream(compile(filter), [[1, 0, 2, 3, 4], false, nil, 9],
        on_debug: &send(self(), {:seen, &1})
      )

    assert Enum.to_list(stream) == ["stop", [9]]

    for value <- [1, 0, 2, 3] do
      assert_received {:seen, seen}
      assert seen == value
    end

    refute_received {:seen, _}
  end

  test "halt inside an update closes the current cursor and cancels pending branches" do
    source = Stream.resource(fn -> 1 end, fn n -> {[n], n + 1} end, &send(self(), {:closed, &1}))
    filter = compile("([1,2,3] | .[] |= if . == 2 then halt else input end), inputs")
    assert Enum.to_list(BeamJQ.stream(filter, source, null_input: true)) == []
    assert_received {:closed, 2}
    refute_received {:closed, _}
  end

  test "halt_error drops the partial array and bypasses try with its status and payload" do
    filter = compile("try (.[] |= if . == 2 then {bad: .} | halt_error(17) else . end) catch .")

    assert [{:error, %BeamJQ.RuntimeError{exit_status: 17, payload: {:value, %{"bad" => 2}}}}] =
             evaluate(filter, [[1, 2, 3], [4]])
  end

  test "a source failure escapes jq try and releases the source" do
    source =
      Stream.resource(
        fn -> 0 end,
        fn
          0 -> {[10], 1}
          1 -> raise "source failed"
        end,
        &send(self(), {:closed, &1})
      )

    filter = compile("try ([1,2] | map_values(input)) catch .")

    assert_raise RuntimeError, "source failed", fn ->
      Enum.to_list(BeamJQ.stream(filter, source, null_input: true))
    end

    assert_received {:closed, 1}
    refute_received {:closed, _}
  end

  test "overlaps, multiple iterations and arbitrary filters retain path evaluation" do
    for target <- ["(.[], .[0])", ".[][]", ".[.key][]", "(.[] | select(.))", ".[1:3]"] do
      assert :fallback = plan(compile("#{target} |= ."), [1, 2])
    end

    assert :fallback = plan(compile(".[] |= ."), %{"a" => 1})
    assert :fallback = plan(compile(".items[] |= ."), %{"items" => nil})
  end

  defp compile(filter) do
    {:ok, program} = BeamJQ.compile(filter)
    program
  end

  defp plan(program, input) do
    {:assignment, _, target, _} = BeamJQ.Program.filter(program)
    ArrayUpdate.plan(target, input)
  end

  defp evaluate(program, inputs) do
    Enum.to_list(BeamJQ.stream(program, inputs, on_error: :emit))
  end
end
