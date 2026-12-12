defmodule BeamJQTest do
  use ExUnit.Case, async: true

  doctest BeamJQ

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

    source =
      Stream.resource(fn -> flunk("input was opened") end, fn _ -> :unused end, fn _ -> :ok end)

    assert Enum.to_list(BeamJQ.stream(identity, source, null_input: true)) == [nil]

    assert {:ok, program} = BeamJQ.compile("., inputs, .")
    assert Enum.to_list(BeamJQ.stream(program, [1, 2], null_input: true)) == [nil, 1, 2, nil]
  end

  test "halt drops pending reads and releases the suspended source" do
    assert {:ok, program} = BeamJQ.compile("(try (input, halt, input) catch .), input")

    source =
      Stream.resource(
        fn -> 0 end,
        fn value ->
          send(self(), {:read, value})
          {[value], value + 1}
        end,
        fn next -> send(self(), {:closed, next}) end
      )

    assert Enum.to_list(BeamJQ.stream(program, source, null_input: true)) == [0]
    assert_received {:read, 0}
    assert_received {:closed, 1}
    refute_received {:read, _}
  end

  test "a compiled range streams a prefix of a large interval" do
    assert {:ok, program} = BeamJQ.compile("range(.start; 1000000000000; 3)")
    assert Enum.take(BeamJQ.stream(program, [%{"start" => 2}]), 3) == [2, 5, 8]
    assert Enum.take(BeamJQ.stream(program, [%{"start" => -1}]), 3) == [-1, 2, 5]
  end

  test "limit stops reading its generator after the requested number of outputs" do
    assert {:ok, program} = BeamJQ.compile("limit(2; inputs), 9")

    source =
      Stream.resource(
        fn -> 0 end,
        fn value ->
          send(self(), {:read, value})
          {[value], value + 1}
        end,
        fn next -> send(self(), {:closed, next}) end
      )

    assert Enum.to_list(BeamJQ.stream(program, source, null_input: true)) == [0, 1, 9]
    assert_receive {:read, 0}
    assert_receive {:read, 1}
    assert_receive {:closed, 2}
    refute_received {:read, 2}
  end

  test "first and nth read only through their selected input and close the source" do
    assert {:ok, program} = BeamJQ.compile("[first(inputs), nth(1; inputs)]")

    source =
      Stream.resource(
        fn -> 0 end,
        fn value ->
          send(self(), {:read, value})
          {[value], value + 1}
        end,
        fn next -> send(self(), {:closed, next}) end
      )

    assert Enum.to_list(BeamJQ.stream(program, source, null_input: true)) == [[0, 2]]
    assert_receive {:read, 0}
    assert_receive {:read, 1}
    assert_receive {:read, 2}
    assert_receive {:closed, 3}
    refute_received {:read, 3}
  end

  test "empty, null, and an empty array produce different streams" do
    for {filter, expected} <- [{"empty", []}, {"null", [nil]}, {"[]", [[]]}] do
      assert {:ok, program} = BeamJQ.compile(filter)
      assert Enum.to_list(BeamJQ.stream(program, [0])) == expected
    end
  end

  test "compile reports unsupported syntax before a stream is created" do
    for source <- ["", ",1", "1,", "1 2", "1e", "[1,]", "inputs()", ".a[", "(.a", ".a |"] do
      assert {:error, message} = BeamJQ.compile(source)
      assert is_binary(message) and message != ""
    end
  end

  test "format templates require complete quotes and interpolation expressions" do
    for source <- ["@", ~S'@json "unfinished', ~S'@text "\(.a"', ~S'@json "\()"', ~S'@text "\v"'] do
      assert {:error, message} = BeamJQ.compile(source)
      assert is_binary(message) and message != ""
    end
  end

  test "comparison chains require explicit grouping" do
    for source <- ["1 < 2 < 3", "1 == 1 == true", "1 >= 2 != false"] do
      assert {:error, "expected parentheses around chained comparisons" <> _} =
               BeamJQ.compile(source)
    end

    assert {:ok, program} = BeamJQ.compile("(1 < 2) == true")
    assert Enum.to_list(BeamJQ.stream(program, [nil])) == [true]
  end

  test "undefined variables and function signatures fail during compilation" do
    for {source, message} <- [
          {"(. as $x | $x), $x", "$x is not defined"},
          {"def f(a): a; f", "f/0 is not defined"},
          {"def f: later; def later: .; f", "later/0 is not defined"},
          {"(def local: 1; local), local", "local/0 is not defined"}
        ] do
      assert {:error, ^message} = BeamJQ.compile(source)
    end
  end

  test "malformed binding and definition syntax fails during compilation" do
    for source <- [
          ". as x | .",
          ". as $ x | .",
          ". as $x",
          "def f: 1;",
          "def f(): 1; f",
          "def f(x): x; f()",
          "1+def f: 2; f"
        ] do
      assert {:error, message} = BeamJQ.compile(source)
      assert is_binary(message) and message != ""
    end
  end

  test "a bound result from a filter argument can stop the shared input stream early" do
    assert {:ok, program} = BeamJQ.compile("def run(f): f; run(inputs) as $x | [$x, .]")

    input =
      Stream.resource(
        fn -> 0 end,
        fn value ->
          send(self(), {:read, value})
          {[value], value + 1}
        end,
        fn next -> send(self(), {:closed, next}) end
      )

    assert Enum.take(BeamJQ.stream(program, input), 1) == [[1, 0]]
    assert_received {:read, 0}
    assert_received {:read, 1}
    assert_received {:closed, 2}
    refute_received {:read, 2}
  end

  test "recursive filters reuse the compiled program across independent evaluations" do
    assert {:ok, program} = BeamJQ.compile("def down: if . > 0 then .-1 | down else . end; down")
    assert Enum.to_list(BeamJQ.stream(program, [3_000, 2])) == [0, 0]
    assert Enum.to_list(BeamJQ.stream(program, [-3])) == [-3]
  end

  test "any and all stop consuming an open input stream when they have a result" do
    for {filter, expected} <- [
          {"any(inputs; . == 2)", true},
          {"all(inputs; . < 2)", false}
        ] do
      assert {:ok, program} = BeamJQ.compile(filter)

      input =
        Stream.resource(
          fn -> 1 end,
          fn value ->
            send(self(), {:read, value})
            {[value], value + 1}
          end,
          fn next -> send(self(), {:closed, next}) end
        )

      assert Enum.take(BeamJQ.stream(program, input, null_input: true), 1) == [expected]
      assert_received {:read, 1}
      assert_received {:read, 2}
      assert_received {:closed, 3}
      refute_received {:read, 3}
    end
  end

  test "extrema report comparison depth errors only when comparing multiple candidates" do
    too_deep = Enum.reduce(1..10_001, [], fn _, value -> [value] end)

    for filter <- ["min", "max", "min_by(.)", "max_by(.)"] do
      assert {:ok, program} = BeamJQ.compile("try (#{filter} | length) catch .")

      assert Enum.to_list(BeamJQ.stream(program, [[too_deep], [too_deep, too_deep]])) ==
               [1, "Comparison too deep"]
    end
  end

  test "ordering preserves input order for NaN keys and compares slices by contents" do
    assert {:ok, program} =
             BeamJQ.compile(
               "(0*(1e308*1e308)) as $key | [sort_by($key), group_by($key), unique_by($key)]"
             )

    input = [8, 7, 6, 5, 4, 3, 2, 1]
    groups = Enum.map(input, &[&1])
    assert Enum.to_list(BeamJQ.stream(program, [input])) == [[input, groups, input]]

    assert {:ok, program} = BeamJQ.compile("[.[0:2], .[1:3]] | unique")
    assert Enum.to_list(BeamJQ.stream(program, [[1, 2, 3]])) == [[[1, 2], [2, 3]]]
  end

  test "sorting and grouping filters report comparison errors for deeply nested keys" do
    allowed = Enum.reduce(1..10_000, [], fn _, value -> [value] end)
    too_deep = [allowed]

    assert {:ok, program} = BeamJQ.compile("try (sort | length) catch .")
    assert Enum.to_list(BeamJQ.stream(program, [[allowed, allowed]])) == [2]

    for filter <- ["sort", "sort_by(.)", "group_by(.)", "unique", "unique_by(.)"] do
      assert {:ok, program} = BeamJQ.compile("try (#{filter} | length) catch .")

      assert Enum.to_list(BeamJQ.stream(program, [[too_deep, too_deep]])) == [
               "Comparison too deep"
             ]
    end
  end

  test "has streams computed keys without reading ahead" do
    assert {:ok, program} = BeamJQ.compile("[null, false] | has(inputs)")

    input =
      Stream.resource(
        fn -> 0 end,
        fn value ->
          send(self(), {:read, value})
          {[value], value + 1}
        end,
        fn next -> send(self(), {:closed, next}) end
      )

    assert Enum.take(BeamJQ.stream(program, input, null_input: true), 2) == [true, true]
    assert_received {:read, 0}
    assert_received {:read, 1}
    assert_received {:closed, 2}
    refute_received {:read, 2}
  end

  test "select can stop after the first truthy predicate result without reading ahead" do
    assert {:ok, program} = BeamJQ.compile("7 | select(inputs > 1)")

    input =
      Stream.resource(
        fn -> 1 end,
        fn value ->
          send(self(), {:read, value})
          {[value], value + 1}
        end,
        fn next -> send(self(), {:closed, next}) end
      )

    assert Enum.take(BeamJQ.stream(program, input, null_input: true), 1) == [7]
    assert_received {:read, 1}
    assert_received {:read, 2}
    assert_received {:closed, 3}
    refute_received {:read, 3}
  end

  test "recursive descent and recurse reject malformed expressions" do
    for source <- ["..name", "recurse()", "recurse(.; true; false)", "recurse(.;)"] do
      assert {:error, _message} = BeamJQ.compile(source)
    end
  end

  test "recursive descent reaches a deeply nested leaf" do
    assert {:ok, program} = BeamJQ.compile(".. | if . == 0 then . else empty end")
    input = Enum.reduce(1..20_000, 0, fn _, value -> %{"child" => [value]} end)
    assert Enum.to_list(BeamJQ.stream(program, [input])) == [0]
  end

  test "recurse visits the root without running the step and streams long linear traversals" do
    assert {:ok, fails} = BeamJQ.compile(~S'recurse(error("step"))')
    output = BeamJQ.stream(fails, [1])
    assert Enum.take(output, 1) == [1]
    assert_raise BeamJQ.RuntimeError, "step", fn -> Enum.take(output, 2) end

    assert {:ok, increments} = BeamJQ.compile("recurse(.+1)")
    assert BeamJQ.stream(increments, [0]) |> Stream.drop(100_000) |> Enum.take(1) == [100_000]
  end

  test "path streams generated indices without capturing the rest of the input" do
    assert {:ok, program} = BeamJQ.compile("path(.[inputs])")

    input =
      Stream.resource(
        fn -> 1 end,
        fn value ->
          send(self(), {:read, value})
          {[value], value + 1}
        end,
        fn next -> send(self(), {:closed, next}) end
      )

    assert Enum.take(BeamJQ.stream(program, input, null_input: true), 2) == [[1], [2]]
    assert_received {:read, 1}
    assert_received {:read, 2}
    assert_received {:closed, 3}
    refute_received {:read, 3}
  end

  test "explicit path operations enforce jq's path depth limit" do
    boundary = List.duplicate(0, 10_000)
    too_deep = [0 | boundary]

    assert {:ok, program} = BeamJQ.compile("try getpath(inputs) catch .")
    assert Enum.to_list(BeamJQ.stream(program, [boundary], null_input: true)) == [nil]

    for {source, paths} <- [
          {"getpath(inputs)", [too_deep]},
          {"setpath(inputs; 1)", [too_deep]},
          {"delpaths(inputs)", [[too_deep]]}
        ] do
      assert {:ok, program} = BeamJQ.compile("try (#{source}) catch .")
      assert Enum.to_list(BeamJQ.stream(program, paths, null_input: true)) == ["Path too deep"]
    end
  end

  test "assignments require two operands and parentheses for chaining" do
    for source <- [
          ".a =",
          "|= .",
          ".a = .b = 1",
          ".a |= .b = 1",
          ".a +=",
          ".a += .b //= 1",
          ".a //= .b %= 1",
          ".a / = 1"
        ] do
      assert {:error, _message} = BeamJQ.compile(source)
    end

    assert {:ok, program} = BeamJQ.compile(".a = (.b = 1)")
    assert Enum.to_list(BeamJQ.stream(program, [%{}])) == [%{"a" => %{"b" => 1}}]
  end

  test "compound assignment streams a shared operand per document without advancing the source" do
    assert {:ok, program} = BeamJQ.compile("{a: 10, b: 20} | (.a,.b) += inputs")

    input =
      Stream.resource(
        fn -> 1 end,
        fn value ->
          send(self(), {:read, value})
          {[value], value + 1}
        end,
        fn next -> send(self(), {:closed, next}) end
      )

    assert Enum.take(BeamJQ.stream(program, input, null_input: true), 1) == [
             %{"a" => 11, "b" => 21}
           ]

    assert_received {:read, 1}
    assert_received {:closed, 2}
    refute_received {:read, 2}
  end

  test "plain assignment streams replacements without reading subsequent inputs" do
    assert {:ok, program} = BeamJQ.compile(".a = inputs")

    input =
      Stream.resource(
        fn -> 1 end,
        fn value ->
          send(self(), {:read, value})
          {[value], value + 1}
        end,
        fn next -> send(self(), {:closed, next}) end
      )

    assert Enum.take(BeamJQ.stream(program, input, null_input: true), 1) == [%{"a" => 1}]
    assert_received {:read, 1}
    assert_received {:closed, 2}
    refute_received {:read, 2}
  end

  test "fold syntax requires an initializer, an update, and a simple binding" do
    for source <- [
          "reduce .[] (0; .)",
          "reduce .[] as $item (0)",
          "reduce .[] as $item (0; .; .)",
          "foreach .[] as $item (0; .; .; .)",
          "foreach 1, 2 as $item (0; .)"
        ] do
      assert {:error, message} = BeamJQ.compile(source)
      assert is_binary(message) and message != ""
    end
  end

  test "the item binding is visible only in the update and extract" do
    for source <- [
          "reduce $item as $item (0; .)",
          "foreach .[] as $item ($item; .)",
          "(reduce .[] as $item (0; .+$item)), $item"
        ] do
      assert {:error, "$item is not defined"} = BeamJQ.compile(source)
    end
  end

  test "foreach can stop an infinite input stream after the requested outputs" do
    assert {:ok, program} = BeamJQ.compile("foreach inputs as $item (0; .+$item)")

    input =
      Stream.resource(
        fn -> 1 end,
        fn value ->
          send(self(), {:read, value})
          {[value], value + 1}
        end,
        fn next -> send(self(), {:closed, next}) end
      )

    assert Enum.take(BeamJQ.stream(program, input, null_input: true), 3) == [1, 3, 6]
    assert_received {:read, 1}
    assert_received {:read, 2}
    assert_received {:read, 3}
    assert_received {:closed, 4}
    refute_received {:read, 4}
  end

  test "foreach emits an update before evaluating a later branch of that update" do
    assert {:ok, program} =
             BeamJQ.compile(~S'foreach .[] as $item (0; .+$item, error("later"))')

    results = BeamJQ.stream(program, [[4]])
    assert Enum.take(results, 1) == [4]
    assert_raise BeamJQ.RuntimeError, "later", fn -> Enum.take(results, 2) end
  end

  test "reduce can consume a lazy source without collecting its items" do
    assert {:ok, program} = BeamJQ.compile("reduce inputs as $item (0; .+$item)")
    input = Stream.iterate(1, &(&1 + 1)) |> Stream.take(20_000)
    assert Enum.to_list(BeamJQ.stream(program, input, null_input: true)) == [200_010_000]
  end

  test "malformed alternative and error-handling syntax fails at compile time" do
    for source <- [
          "false //",
          "// true",
          "try",
          "try . catch",
          "try 1/0 catch .",
          "error()",
          ".a?//0"
        ] do
      assert {:error, message} = BeamJQ.compile(source)
      assert is_binary(message) and message != ""
    end
  end

  test "alternative emits its first truthy value without exhausting or opening the source" do
    assert {:ok, program} = BeamJQ.compile("(false, 1, inputs) // 2")

    source =
      Stream.resource(fn -> flunk("input was opened") end, fn _ -> :unused end, fn _ -> :ok end)

    assert Enum.take(BeamJQ.stream(program, source, null_input: true), 1) == [1]
  end

  test "emitted exceptions expose structured error payloads as ordinary Elixir values" do
    assert {:ok, program} = BeamJQ.compile("error({z: [1, {a: 2}], b: false})")

    assert [
             {:error,
              %BeamJQ.RuntimeError{payload: {:value, %{"z" => [1, %{"a" => 2}], "b" => false}}}}
           ] = Enum.to_list(BeamJQ.stream(program, [nil], on_error: :emit))
  end

  test "catch preserves exceptions raised by the Elixir input source" do
    assert {:ok, program} = BeamJQ.compile("try inputs catch 9")

    source =
      Stream.resource(
        fn -> :started end,
        fn _ -> raise "source failed" end,
        fn _ -> send(self(), :closed) end
      )

    assert_raise RuntimeError, "source failed", fn ->
      program |> BeamJQ.stream(source, null_input: true, on_error: :emit) |> Enum.to_list()
    end

    assert_received :closed
    refute_received :closed
  end

  test "malformed boolean and conditional syntax fails at compile time" do
    for source <- [
          "true and",
          "or false",
          "true andnot",
          "trueor false",
          "not()",
          "not true",
          "iftrue then 1 end",
          "if true then 1",
          "if true then 1 else 2",
          "if true then 1 endless",
          "if false then 1 elif true else 0 end"
        ] do
      assert {:error, message} = BeamJQ.compile(source)
      assert is_binary(message) and message != ""
    end
  end

  test "short-circuiting never opens the source in null input mode" do
    assert {:ok, program} =
             BeamJQ.compile("false and inputs, true or inputs, if false then inputs else . end")

    source =
      Stream.resource(fn -> flunk("input was opened") end, fn _ -> :unused end, fn _ -> :ok end)

    assert Enum.to_list(BeamJQ.stream(program, source, null_input: true)) == [false, true, nil]
  end

  test "conditional output is lazy across results from its condition" do
    assert {:ok, program} = BeamJQ.compile("if true, .test then . else 2 end")
    results = BeamJQ.stream(program, [1])

    assert Enum.take(results, 1) == [1]

    assert_raise BeamJQ.RuntimeError, ~s'Cannot index number with string ("test")', fn ->
      Enum.take(results, 2)
    end
  end

  test "arithmetic emits earlier products lazily before a later operand error" do
    assert {:ok, program} = BeamJQ.compile("(.a, .b) / (1, 0), 9")
    results = BeamJQ.stream(program, [%{"a" => 2, "b" => 4}])
    assert Enum.take(results, 2) == [2, 4]

    assert_raise BeamJQ.RuntimeError,
                 "number (2) and number (0) cannot be divided because the divisor is zero",
                 fn -> Enum.take(results, 3) end
  end

  test "binary arithmetic advances one shared input source in jq order" do
    assert {:ok, program} = BeamJQ.compile("inputs - inputs")

    input =
      Stream.resource(
        fn -> 0 end,
        fn value ->
          send(self(), {:read, value})
          {[value], value + 1}
        end,
        fn next -> send(self(), {:closed, next}) end
      )

    assert Enum.take(BeamJQ.stream(program, input), 1) == [1]
    assert_received {:read, 0}
    assert_received {:read, 1}
    assert_received {:read, 2}
    assert_received {:closed, 3}
    refute_received {:read, 3}
  end

  test "malformed object members and constant nonstring keys fail at compile time" do
    for source <- ["{a:}", "{a:1,,}", "{.a: 1}", "{(.name)}"] do
      assert {:error, _} = BeamJQ.compile(source)
    end

    assert {:error, "Cannot use number (1) as object key"} = BeamJQ.compile("{(1): 2}")

    assert {:error, "Cannot use array ([1,2,3]) as object key"} =
             BeamJQ.compile("{([(1, 2), 3]): 4}")
  end

  test "a collecting filter discards partial arrays when its body raises" do
    assert {:ok, program} = BeamJQ.compile("1, [.[] | .name], 2")
    results = BeamJQ.stream(program, [[%{"name" => "Ada"}, false]])
    assert Enum.take(results, 1) == [1]

    assert [
             1,
             {:error,
              %BeamJQ.RuntimeError{message: ~s'Cannot index boolean with string ("name")'}}
           ] =
             Enum.to_list(BeamJQ.stream(program, [[%{"name" => "Ada"}, false]], on_error: :emit))
  end

  test "object fields generate each combination lazily" do
    assert {:ok, program} = BeamJQ.compile("{name: .[] | .name, value: (1, 2)}")
    results = BeamJQ.stream(program, [[%{"name" => "Ada"}, false]])

    assert Enum.take(results, 2) == [
             %{"name" => "Ada", "value" => 1},
             %{"name" => "Ada", "value" => 2}
           ]

    assert_raise BeamJQ.RuntimeError, ~s'Cannot index boolean with string ("name")', fn ->
      Enum.take(results, 3)
    end
  end

  test "the slice syntax requires at least one bound" do
    for source <- [".[:]", ".[1:2:3]", ".[1:"] do
      assert {:error, message} = BeamJQ.compile(source)
      assert is_binary(message)
    end
  end

  test "string slicing preserves the Unicode conversion error for malformed binaries" do
    assert_raise UnicodeConversionError, fn ->
      BeamJQ.Path.access(<<"a", 255>>, BeamJQ.Path.slice_key(0, 1))
    end
  end

  test "halt_error preserves its payload and terminates the whole input stream" do
    assert {:ok, program} = BeamJQ.compile(~S'., [try ({"failure": .} | halt_error(17)) catch .]')

    assert [
             1,
             {:error, %BeamJQ.RuntimeError{exit_status: 17, payload: {:value, %{"failure" => 1}}}}
           ] =
             Enum.to_list(BeamJQ.stream(program, [1, 2], on_error: :emit))
  end

  test "compile arguments are available as jq positional arguments" do
    assert {:ok, program} = BeamJQ.compile(~S'$ARGS.positional', arguments: ["one", 2])
    assert [["one", 2]] = Enum.to_list(BeamJQ.stream(program, [nil]))
  end

  test "public option validation preserves keyword diagnostics and stream error precedence" do
    assert_raise ArgumentError, ~r/unknown keys \[:unknown\]/, fn ->
      BeamJQ.compile(".", unknown: false)
    end

    assert {:ok, program} = BeamJQ.compile(".")

    assert_raise ArgumentError, ~r/duplicate keys \[:null_input\]/, fn ->
      BeamJQ.stream(program, [], null_input: true, null_input: false)
    end

    assert_raise ArgumentError, "expected :null_input to be a boolean, got: 1", fn ->
      BeamJQ.stream(program, [], null_input: 1, on_error: :ignore)
    end

    assert_raise ArgumentError, "expected :on_error to be :raise or :emit, got: :ignore", fn ->
      BeamJQ.stream(program, [], null_input: true, on_error: :ignore)
    end
  end

  test "debug and stderr deliver values through library callbacks" do
    assert {:ok, program} = BeamJQ.compile(~S'{x: .} | debug(.x, .x + 1) | stderr')
    debug = fn value -> send(self(), {:debug, value}) end
    stderr = fn value -> send(self(), {:stderr, value}) end

    assert [%{"x" => 1}] =
             Enum.to_list(BeamJQ.stream(program, [1], on_debug: debug, on_stderr: stderr))

    assert_received {:debug, 1}
    assert_received {:debug, 2.0}
    assert_received {:stderr, %{"x" => 1}}
  end

  test "iteration evaluates downstream filters only as their results are requested" do
    assert {:ok, program} = BeamJQ.compile(".[] | .name")
    results = BeamJQ.stream(program, [[%{"name" => "Ada"}, false, %{"name" => "Grace"}]])
    assert Enum.take(results, 1) == ["Ada"]

    assert_raise BeamJQ.RuntimeError, ~s'Cannot index boolean with string ("name")', fn ->
      Enum.to_list(results)
    end
  end

  test "a grouped optional filter preserves prior results and resumes after its scope" do
    assert {:ok, program} = BeamJQ.compile("(.[] | inputs | .name)?, .")
    last = %{"name" => "Grace"}
    source = [[0], %{"name" => "Ada"}, false, last]

    assert Enum.to_list(BeamJQ.stream(program, source, on_error: :emit)) == ["Ada", [0], last]
  end

  test "pipeline results are lazy across comma branches" do
    assert {:ok, program} = BeamJQ.compile("(.valid, .invalid) | .name")
    input = %{"valid" => %{"name" => "Ada"}, "invalid" => []}
    results = BeamJQ.stream(program, [input])

    assert Enum.take(results, 1) == ["Ada"]

    assert_raise BeamJQ.RuntimeError, ~s'Cannot index array with string ("name")', fn ->
      Enum.to_list(results)
    end
  end

  test "emitted errors end the current invocation and leave the source available" do
    assert {:ok, program} = BeamJQ.compile("., .name, 7")

    input = %{"name" => "Ada"}

    assert [
             1,
             {:error,
              %BeamJQ.RuntimeError{message: ~s'Cannot index number with string ("name")'}},
             ^input,
             "Ada",
             7
           ] = Enum.to_list(BeamJQ.stream(program, [1, input], on_error: :emit))
  end

  test "a source failure during a pipe releases the source once" do
    assert {:ok, program} = BeamJQ.compile(". | inputs | .name")

    source =
      Stream.resource(
        fn -> :initial end,
        fn
          :initial -> {[0], :started}
          :started -> raise "source failed"
        end,
        fn _ -> send(self(), :closed) end
      )

    assert_raise RuntimeError, "source failed", fn ->
      program |> BeamJQ.stream(source) |> Enum.to_list()
    end

    assert_received :closed
    refute_received :closed
  end
end
