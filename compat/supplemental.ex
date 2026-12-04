defmodule BeamJQ.Compatibility.Supplemental do
  @moduledoc false

  def cases do
    Enum.map(evaluator_cases(), &%{&1 | evaluator?: true}) ++
      [
        test("input across filter invocations", "., input", [3, 1, 2, 4], inputs: [3, 1, 2, 4]),
        test("input exhaustion", "try input catch .", ["break"], inputs: [1]),
        test("output before an uncaught runtime error", ~S'1, error("boom"), 2', [1],
          status: 5,
          stderr: ~r/^jq: error \(at <stdin>:1\): boom\n$/
        )
      ] ++ shell_cases()
  end

  def evaluator_result(test, expected) do
    case BeamJQ.compile(test.filter) do
      {:ok, program} ->
        outputs =
          program |> BeamJQ.stream(test.inputs, null_input: test.null_input) |> Enum.to_list()

        result(expected, %{outputs: outputs, status: 0, stderr: ""})

      {:error, message} ->
        {:fail, "BeamJQ did not compile #{inspect(test.filter)}: #{message}"}
    end
  end

  defp evaluator_cases do
    mixed_values = [%{"a" => [1, nil]}, [], false, "text"]

    [
      test("identity preserves values in order", ".", mixed_values, inputs: mixed_values),
      test("identity with zero inputs", ".", [], inputs: []),
      test("identity with synthetic null", ".", [nil], inputs: [1], null_input: true),
      test("no output", "empty", [], inputs: [1, 2]),
      test("one null", "null", [nil]),
      test("one empty array", "[]", [[]]),
      test("comma emits both numbers for each input", "1, 2", [1, 2, 1, 2], inputs: [nil, 0]),
      test("ordered outputs", "3, 1, 2", [3, 1, 2]),
      test("comma distinguishes null, empty array, and no output", "empty,\n null,\t[ ], -3", [
        nil,
        [],
        -3
      ]),
      test("inputs emits values after the current input", "inputs", [1, nil, []],
        inputs: [0, 1, nil, []]
      ),
      test("inputs accepts no input values", "inputs", [], inputs: []),
      test("inputs with a single current value", "inputs", [], inputs: [0]),
      test("inputs can read every value with synthetic null", "inputs", [0, 1, 2],
        inputs: [0, 1, 2],
        null_input: true
      ),
      test("inputs shares the source across comma branches", "., inputs, inputs, .", [0, 1, 2, 0],
        inputs: [0, 1, 2]
      ),
      test("identity resumes after inputs exhausts the source", "inputs, .", [nil],
        inputs: [],
        null_input: true
      )
    ]
  end

  def result(test, actual) do
    if actual.outputs == test.outputs and actual.status == test.status and
         matches?(test.stderr, actual.stderr) do
      :pass
    else
      {:fail,
       "expected #{inspect(Map.take(test, [:outputs, :status, :stderr]))}\n" <>
         "got      #{inspect(actual)}"}
    end
  end

  defp shell_cases do
    [
      test(
        "shtest:47 inputs preserve embedded NULs in string values",
        "[inputs]",
        [["a\0b", "c\0d", "e"]],
        inputs: ["a\0b", "c\0d", "e"],
        null_input: true
      ),
      test("shtest:209 CRLF separates tokens", "1\r\n+\r\n2", [3]),
      test(
        "shtest:280 debug and stderr return their arguments",
        ~S("test" | debug, stderr),
        ["test", "test"],
        stderr: "[\"DEBUG:\",\"test\"]\ntest"
      ),
      test(
        "shtest:290 named bindings appear in ARGS",
        ~S({$foo, $bar} | ., . == $ARGS.named),
        [%{"foo" => "1", "bar" => 2}, true],
        bindings: %{"foo" => "1", "bar" => 2}
      ),
      test(
        "shtest:387 module import binding order",
        ~S(import "test_bind_order" as check; check::check),
        [true]
      ),
      test("shtest:401 cyclic imports fail to compile", ~S(import "cycle_a" as a; null), [],
        status: 3,
        stderr: ~r/^jq: error: circular import of .*cycle_a\.jq\n\njq: 1 compile error\n$/
      ),
      test("shtest:420 halt stops all output and input consumption", "., halt, 2", [1],
        inputs: [1, 3]
      ),
      test(
        "shtest:448 halt_error returns its status and emits its payload",
        ~S'1, ("xy" | halt_error(11)), 2',
        [1],
        status: 11,
        stderr: "xy"
      ),
      test("shtest:456 halt_error renders an object payload", ~S'{"a":"xyz"} | halt_error(1)', [],
        status: 1,
        stderr: "{\"a\":\"xyz\"}\n"
      ),
      test(
        "shtest:725 multiline syntax error keeps source locations",
        "[\n  try if .\n         then 1\n         else 2\n  catch ]",
        [],
        status: 3,
        stderr:
          ~r/unexpected catch[^\n]*line 5, column 3:.*unterminated 'if'[^\n]*line 2, column 7:.*unterminated 'try'[^\n]*line 2, column 3:/s
      ),
      test("shtest:748 syntax error at end of input", "if\n", [],
        status: 3,
        stderr: ~r/unexpected end of file[^\n]*line 1, column 3:/
      ),
      test("shtest:762 comments extend past a carriage return", "1 # foo\r + 2", [1]),
      test(
        "shtest:792 backslash continues a comment across CRLF",
        "[\r\n1,# comment\r\n2,# comment\\\r\ncomment\r\n3\r\n]",
        [[1, 2, 3]]
      ),
      test(
        "shtest:844 local time observes the timezone",
        ~S'1731627341 | strflocaltime("%F %T %z %Z")',
        ["2024-11-15 08:35:41 +0900 JST"],
        env: [{"TZ", "Asia/Tokyo"}]
      )
    ]
  end

  defp matches?(%Regex{} = pattern, actual), do: Regex.match?(pattern, actual)
  defp matches?(expected, actual), do: expected == actual

  defp test(name, filter, outputs, opts \\ []) do
    %{
      name: name,
      filter: filter,
      inputs: Keyword.get(opts, :inputs, [nil]),
      null_input: Keyword.get(opts, :null_input, false),
      evaluator?: false,
      env: Keyword.get(opts, :env, []),
      bindings: Keyword.get(opts, :bindings, %{}),
      outputs: outputs,
      status: Keyword.get(opts, :status, 0),
      stderr: Keyword.get(opts, :stderr, "")
    }
  end
end
