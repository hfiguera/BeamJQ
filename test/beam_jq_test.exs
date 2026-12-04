defmodule BeamJQTest do
  use ExUnit.Case, async: true

  test "a compiled program can be reused across independent streams" do
    assert {:ok, program} = BeamJQ.compile("., inputs, .")
    first = BeamJQ.stream(program, [1, 2])
    second = BeamJQ.stream(program, [nil, []])

    assert Enum.zip(first, second) == [{1, nil}, {2, []}, {1, nil}]
    assert Enum.to_list(first) == [1, 2, 1]
    assert Enum.to_list(BeamJQ.stream(program, [3])) == [3, 3]
  end

  test "evaluation pulls input lazily and releases the source on early halt" do
    assert {:ok, program} = BeamJQ.compile("., inputs, .")

    source =
      Stream.resource(
        fn ->
          send(self(), :opened)
          0
        end,
        fn value ->
          send(self(), {:read, value})
          {[value], value + 1}
        end,
        fn next -> send(self(), {:closed, next}) end
      )

    results = BeamJQ.stream(program, source)
    refute_received :opened
    assert Enum.take(results, 2) == [0, 1]
    assert_received :opened
    assert_received {:read, 0}
    assert_received {:read, 1}
    assert_received {:closed, 2}
    refute_received {:read, 2}
  end

  test "null input mode only opens the source if the filter consumes it" do
    assert {:ok, identity} = BeamJQ.compile(".")
    source = Stream.map([1], fn _ -> flunk("input was read") end)
    assert Enum.to_list(BeamJQ.stream(identity, source, null_input: true)) == [nil]

    assert {:ok, program} = BeamJQ.compile("., inputs, .")
    assert Enum.to_list(BeamJQ.stream(program, [1, 2], null_input: true)) == [nil, 1, 2, nil]
  end

  test "empty, null, and an empty array produce different streams" do
    for {filter, expected} <- [{"empty", []}, {"null", [nil]}, {"[]", [[]]}] do
      assert {:ok, program} = BeamJQ.compile(filter)
      assert Enum.to_list(BeamJQ.stream(program, [0])) == expected
    end
  end

  test "compile reports unsupported syntax before a stream is created" do
    for source <- ["", ",1", "1,", "1 2", "1.0", ".name", "[1]", "inputs()"] do
      assert {:error, message} = BeamJQ.compile(source)
      assert is_binary(message) and message != ""
    end
  end
end
