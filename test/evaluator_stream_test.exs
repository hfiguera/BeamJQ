defmodule BeamJQ.EvaluatorStreamTest do
  use ExUnit.Case, async: true

  test "the list and range cursors agree with suspended enumerables" do
    sources = [[], [nil, false, [], %{}], 1..8//3, 9..1//-2, 3..3//-1, 3..1//1, 1..3//-1]

    for input <- sources,
        null_input <- [true, false],
        filter <- [
          ".",
          ".x",
          "select(. > 2) | . + 1",
          "inputs",
          "., inputs",
          "., inputs, .",
          "try input catch .",
          "[limit(2; inputs)], input, [inputs]",
          "input_filename, input_line_number, (inputs|input_line_number), input_filename",
          "foreach inputs as $x ([]; . + [$x]; [., input_line_number])",
          "inputs as $x | [., $x, (try input catch .)]"
        ] do
      opts = [null_input: null_input, on_error: :emit, input_filename: "data.json"]
      program = compile(filter)
      wrapped = Stream.map(input, &Function.identity/1)

      assert Enum.to_list(BeamJQ.stream(program, input, opts)) ===
               Enum.to_list(BeamJQ.stream(program, wrapped, opts))
    end
  end

  test "direct reduction handles suspension before the first read, skips and resumable errors" do
    program = compile("select(.x) | .x")
    values = [%{}, %{"x" => 1}, false, %{"x" => nil}, %{"x" => 3}]

    for input <- [values, Stream.map(values, &Function.identity/1)] do
      stream = BeamJQ.stream(program, input, on_error: :emit)
      suspend = fn result, _ -> {:suspend, result} end
      assert {:suspended, :start, next} = Enumerable.reduce(stream, {:suspend, :start}, suspend)
      assert {:suspended, 1, next} = next.({:cont, nil})
      assert {:suspended, {:error, %BeamJQ.RuntimeError{}}, next} = next.({:cont, nil})
      assert {:suspended, 3, next} = next.({:cont, nil})
      assert {:halted, :end} = next.({:cont, :end})

      assert {:suspended, 1, stop} = Enumerable.reduce(stream, {:cont, nil}, suspend)
      assert {:halted, :stop} = stop.({:halt, :stop})
      assert Enum.take(BeamJQ.stream(program, input), 1) == [1]
    end
  end

  test "passing through all inputs depends on the initial input mode" do
    values = 9..1//-2
    assert Enum.to_list(BeamJQ.stream(compile("inputs"), values)) == [7, 5, 3, 1]

    assert Enum.to_list(BeamJQ.stream(compile("inputs"), values, null_input: true)) ==
             [9, 7, 5, 3, 1]

    assert Enum.to_list(BeamJQ.stream(compile("., inputs"), values, null_input: true)) ==
             [nil, 9, 7, 5, 3, 1]

    assert Enum.to_list(BeamJQ.stream(compile("., inputs, ."), values)) == [9, 7, 5, 3, 1, 9]
  end

  test "a stepped range is read only as far as requested" do
    input = 10..1_000_000_000_000//13
    stream = BeamJQ.stream(compile("., inputs"), input)
    assert Enum.take(stream, 4) == [10, 23, 36, 49]
    assert Enum.take(stream, 2) == [10, 23]
  end

  test "one-result filters respect null input, wrong types and error policy" do
    values = [%{"x" => [1]}, nil, 3, %{}, %{"x" => false}]
    assert Enum.to_list(BeamJQ.stream(compile("."), values)) === values
    field = compile(".x")

    assert [[1], nil, {:error, %BeamJQ.RuntimeError{}}, nil, false] =
             Enum.to_list(BeamJQ.stream(field, values, on_error: :emit))

    assert Enum.to_list(BeamJQ.stream(field, values, null_input: true)) == [nil]
    assert Enum.take(BeamJQ.stream(field, values), 2) == [[1], nil]
    assert_raise BeamJQ.RuntimeError, fn -> Enum.to_list(BeamJQ.stream(field, values)) end
  end

  test "selection reads just enough rows and closes the latest cursor" do
    program = compile("select(.x > 2) | {id: .x}")
    stream = BeamJQ.stream(program, source())
    refute_received :opened
    assert Enum.take(stream, 2) == [%{"id" => 3}, %{"id" => 4}]
    assert_received {:closed, 4}
    assert_received :opened
    refute_received {:read, 5}
    refute_received {:closed, _}

    assert Enum.to_list(BeamJQ.stream(program, source(), null_input: true)) == []
    refute_received :opened

    assert [{:error, %BeamJQ.RuntimeError{}}, %{"id" => 4}] =
             Enum.to_list(BeamJQ.stream(program, [3, %{}, %{"x" => 4}], on_error: :emit))
  end

  test "projections finish like the evaluator and preserve failures from the source" do
    for filter <- [".", ".x", "select(.x) | {x}", "., inputs"] do
      program = compile(filter)
      results = BeamJQ.stream(program, [%{"x" => 1}, %{"x" => 2}])
      assert {:halted, 2} = Enumerable.reduce(results, {:cont, 0}, fn _, n -> {:cont, n + 1} end)

      failing =
        Stream.resource(fn -> 0 end, fn _ -> throw(:failed) end, &send(self(), {:closed, &1}))

      assert catch_throw(Enum.to_list(BeamJQ.stream(program, failing, on_error: :emit))) ==
               :failed

      assert_received {:closed, 0}
      refute_received {:closed, _}
    end
  end

  test "suspension resumes at the next output and closes the latest cursor exactly once" do
    for filter <- [".", ".x", "., inputs", "., ., inputs"] do
      stream = BeamJQ.stream(compile(filter), source())
      refute_received :opened

      {:suspended, _, resume} =
        Enumerable.reduce(stream, {:cont, nil}, fn x, _ -> {:suspend, x} end)

      assert_received :opened
      assert_received {:read, 1}
      refute_received {:read, _}
      refute_received {:closed, _}

      {:suspended, _, finish} = resume.({:cont, nil})
      reads = if filter == "., ., inputs", do: 1, else: 2
      if reads == 2, do: assert_received({:read, 2})
      refute_received {:read, _}
      assert {:halted, :stop} = finish.({:halt, :stop})
      assert_received {:closed, ^reads}
      refute_received {:closed, _}
    end
  end

  test "runtime failures and downstream exceptions close the source after the last read" do
    for filter <- [".x", "., inputs", "inputs | .x"] do
      stream = BeamJQ.stream(compile(filter), source())

      assert_raise RuntimeError, "downstream", fn ->
        Enum.each(stream, fn _ -> raise "downstream" end)
      end

      count = if filter == "inputs | .x", do: 2, else: 1
      assert_received {:closed, ^count}
      refute_received {:closed, _}
    end

    assert_raise BeamJQ.RuntimeError, "stop", fn ->
      Enum.to_list(BeamJQ.stream(compile(~S'input | error("stop")'), source()))
    end

    assert_received {:closed, 2}
    refute_received {:closed, _}
  end

  test "the last value of a bounded source survives halt and metadata advances once per read" do
    stream = Stream.take(source(), 3)

    program =
      compile("[inputs | [.x, input_line_number]], input_line_number, (try input catch .)")

    assert Enum.to_list(BeamJQ.stream(program, stream, null_input: true)) ==
             [[[1, 1], [2, 2], [3, 3]], 3, "break"]

    assert_received {:closed, 3}
    refute_received {:closed, _}
  end

  test "array continuation restores the captured scope and keeps updated fold and limit frames" do
    filter = compile("limit(3; .[] as $x | $x, ($x + 10)), reduce .[] as $x (0; . + $x)")
    assert Enum.to_list(BeamJQ.stream(filter, [[1, 2, 3], [], [4]])) == [1, 11, 2, 6, 0, 4, 14, 4]

    assert Enum.to_list(BeamJQ.stream(compile("path(.[] | .x)"), [[%{}, %{}]])) == [
             [0, "x"],
             [1, "x"]
           ]
  end

  test "small and wide objects convert nested values in outputs, callbacks and error payloads" do
    for n <- 0..6 do
      members = for i <- 1..n//1, do: ~s|"#{i}": [#{i}, {x: (#{i} + 1)}]|
      object = "{" <> Enum.join(members, ",") <> "}"
      value = Map.new(1..n//1, fn i -> {Integer.to_string(i), [i, %{"x" => i + 1.0}]} end)
      opts = [on_debug: &send(self(), {:seen, &1}), on_error: :emit]
      program = compile("#{object} | debug | ., error(.)")

      assert [^value, {:error, %BeamJQ.RuntimeError{payload: {:value, ^value}}}] =
               Enum.to_list(BeamJQ.stream(program, [nil], opts))

      assert_received {:seen, ^value}
    end
  end

  test "only the public result loses jq field order and decimal spelling" do
    program = compile("{z: 1.250, a: .}")

    for inputs <- [[1, 2], 1..2, Stream.map(1..2, & &1)] do
      internal = BeamJQ.Evaluator.events(program, inputs, false, [])

      assert Enum.map(internal, fn {:value, object} -> BeamJQ.JSON.encode(object) end) ==
               [~S|{"z":1.250,"a":1}|, ~S|{"z":1.250,"a":2}|]

      assert Enum.to_list(BeamJQ.stream(program, inputs)) ===
               [%{"z" => 1.25, "a" => 1}, %{"z" => 1.25, "a" => 2}]
    end
  end

  defp source do
    Stream.resource(
      fn ->
        send(self(), :opened)
        0
      end,
      fn n ->
        send(self(), {:read, n + 1})
        {[%{"x" => n + 1}], n + 1}
      end,
      &send(self(), {:closed, &1})
    )
  end

  defp compile(filter) do
    {:ok, program} = BeamJQ.compile(filter)
    program
  end
end
