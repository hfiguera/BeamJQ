defmodule BeamJQ.RegexPreparationTest do
  use ExUnit.Case, async: true

  alias BeamJQ.{RegexEngine, RuntimeError}

  test "short boolean predicates agree with the general regex engine" do
    patterns = ["abc", "^abc", "^abc$", "^abc[0-9]+$", "^abc[A-z]+$", "^abc[0-9]+", "a.c"]

    subjects = [
      "",
      "abc",
      "xabc",
      "abc0",
      "abc123",
      "abcZ",
      "abc_",
      "abc9z",
      "abcé",
      "✓abc",
      "abc\n",
      "abc1\n",
      "abc1\r\n",
      "abc\nabc2",
      "abc" <> String.duplicate("9", 126)
    ]

    for pattern <- patterns, flags <- [nil, "i", "n"] do
      prepared = RegexEngine.prepare(pattern, flags)
      reference = RegexEngine.prepare("(?:#{pattern})", flags)

      for subject <- subjects do
        assert RegexEngine.run(subject, prepared, true) ==
                 RegexEngine.run(subject, reference, true)
      end
    end
  end

  test "word boundaries include combining marks and connector punctuation" do
    {:ok, program} = BeamJQ.compile(~S'[test("^\\b"), test("^\\B"), test("a\\B")]')

    assert Enum.to_list(BeamJQ.stream(program, ["a\u0304", "‿", "-"])) ==
             [[true, false, true], [true, false, false], [false, true, false]]

    for {pattern, subject} <- [{~S"[\b]", "\b"}, {~S"\\b", "\\b"}, {~S"\Q\b\E", "\\b"}] do
      assert RegexEngine.run(subject, RegexEngine.prepare(pattern, ""), true) == {:ok, true}
    end
  end

  test "literal test and match each compile once across repeated enumerations" do
    calls =
      compilations(fn ->
        {:ok, program} = BeamJQ.compile(~S'map([test("^ab"), match("(?<x>b)";"ig")])')
        stream = BeamJQ.stream(program, [["ab", "B", "x"]])

        for _ <- 1..2 do
          assert [[[true, %{"string" => "b"}], [false, %{"string" => "B"}], [false]]] =
                   Enum.to_list(stream)
        end
      end)

    assert calls == ["^ab", "(?<x>b)"]
  end

  test "compiled programs share no subject-specific state across tasks" do
    {:ok, program} = BeamJQ.compile(~S'[match("(?<part>a|ab)";"gl") | .captures[0].string]')
    inputs = ["ab", "aba", "x", "aa"]

    results =
      Task.async_stream(inputs, fn subject ->
        Enum.to_list(BeamJQ.stream(program, [subject]))
      end)

    assert Enum.to_list(results) == [ok: [["ab"]], ok: [["ab", "a"]], ok: [[]], ok: [["a", "a"]]]
  end

  test "literal errors wait for evaluation and preserve subject priority" do
    {:ok, program} = BeamJQ.compile(~S'if . == null then 0 else test("[") end')
    assert Enum.take(BeamJQ.stream(program, [nil, "abc"]), 1) == [0]

    assert_raise RuntimeError, "Regex failure: premature end of char-class", fn ->
      Enum.to_list(BeamJQ.stream(program, ["abc"]))
    end

    assert [
             {:error,
              %RuntimeError{message: "number (1) cannot be matched, as it is not a string"}},
             {:error, %RuntimeError{message: "Regex failure: premature end of char-class"}},
             0
           ] = Enum.to_list(BeamJQ.stream(program, [1, "abc", nil], on_error: :emit))
  end

  test "dynamic arguments run on every call, reusing one preparation per stream" do
    {:ok, program} = BeamJQ.compile(~S'map([match(input;input) | .string])')
    inputs = [["aA", "Aa", "aa", "b", "a"], "ig", "a", "ig", "a", "", "a", "", "b", "", "a"]

    calls =
      compilations(fn ->
        stream = BeamJQ.stream(program, inputs)

        for _ <- 1..2 do
          assert Enum.to_list(stream) == [[["a", "A"], ["A", "a"], ["a"], ["b"], ["a"]]]
        end
      end)

    assert calls == ["a", "a", "b", "a", "a", "a", "b", "a"]
  end

  test "a dynamic preparation supports both boolean and global capture results" do
    pattern = "(?<word>\\p{Word}+)"
    assert {{:ok, true}, cache} = RegexEngine.run_cached("é", pattern, "g", true, nil)

    assert {{:ok, {:array, [first, last]}}, ^cache} =
             RegexEngine.run_cached("one 💡 two", pattern, "g", false, cache)

    assert first.fields["string"] == "one"
    assert last.fields["string"] == "two"

    assert {{:error, %RuntimeError{}}, ^cache} =
             RegexEngine.run_cached(1, pattern, "g", true, cache)

    assert {{:error, %RuntimeError{}}, ^cache} =
             RegexEngine.run_cached("x", "[", "g", true, cache)
  end

  test "large dynamic keys are evaluated without being retained" do
    flags = String.duplicate("i", 10_000)
    assert {{:ok, true}, nil} = RegexEngine.run_cached("A", "a", flags, true, nil)
  end

  test "literal shortcuts preserve user definitions and array arguments" do
    {:ok, program} =
      BeamJQ.compile(
        ~S'def test(x): x; def match(x;y): y; [test("["),match("a";"z"),test("a";"i")]'
      )

    assert Enum.to_list(BeamJQ.stream(program, ["A"])) == [["[", "z", true]]
    {:ok, program} = BeamJQ.compile(~S'[test(["a","i"]), match(["a","ig"]).string]')
    assert Enum.to_list(BeamJQ.stream(program, ["Aa"])) == [[true, "A", "a"]]
  end

  # Trace only this worker, leaving other async tests and their regexes alone.
  defp compilations(operation) do
    Code.ensure_loaded!(RegexEngine)
    session = :trace.session_create(:regex_preparation, self(), [])

    try do
      :trace.function(session, {RegexEngine, :compile, 2}, true, [:local])

      task =
        Task.async(fn ->
          :trace.process(session, self(), true, [:call])
          operation.()
        end)

      Task.await(task)
      collect(task.pid, :trace.delivered(session, task.pid))
    after
      :trace.session_destroy(session)
    end
  end

  defp collect(pid, ref) do
    receive do
      {:trace, ^pid, :call, {RegexEngine, :compile, [pattern, _]}} ->
        [pattern | collect(pid, ref)]

      {:trace_delivered, ^pid, ^ref} ->
        []
    after
      1000 -> flunk("missing regex compilation trace")
    end
  end
end
