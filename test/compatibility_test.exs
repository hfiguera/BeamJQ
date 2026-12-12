defmodule BeamJQ.CompatibilityTest do
  use ExUnit.Case, async: false

  alias BeamJQ.Compatibility.{Fixtures, Reference, Report, Supplemental, Upstream}

  test "upstream fixtures set PAGER for $ENV and env, then restore its original value" do
    original = System.get_env("PAGER")
    on_exit(fn -> System.put_env([{"PAGER", original}]) end)

    cases = Fixtures.parse!(~s([$ENV.PAGER, env.PAGER]\nnull\n["less","less"]), "pager.test")

    for pager <- [nil, "more"] do
      System.put_env([{"PAGER", pager}])

      assert [{"BeamJQ upstream pager.test", [{"pager.test:1", :pass}]}] =
               Upstream.results([%{name: "pager.test", cases: cases}], true)

      assert System.get_env("PAGER") == pager
    end
  end

  test "every advertised builtin signature resolves" do
    for signature <- BeamJQ.Builtins.signatures() do
      [name, arity] = String.split(signature, "/")
      count = String.to_integer(arity)

      filter =
        if count == 0, do: name, else: "#{name}(#{Enum.join(List.duplicate(".", count), ";")})"

      assert {:ok, _program} = BeamJQ.compile(filter)
    end
  end

  test "fixture parsing preserves case lines, output counts, and jq-specific literals" do
    fixture = """
    # Comment
    empty
    null

    null
    null
    null
    # A comment can terminate the previous case
    []
    [Infinity,NaN]
    []
    """

    assert [
             %{line: 2, expected: {:outputs, []}},
             %{line: 5, expected: {:outputs, ["null"]}},
             %{line: 9, inputs: ["[Infinity,NaN]"], expected: {:outputs, ["[]"]}}
           ] = Fixtures.parse!(fixture, "fixture.test")
  end

  test "fixture parsing handles both compile failure markers" do
    fixture = """
    %%FAIL
    if
    jq: error: unexpected end of file
        if
          ^

    %%FAIL IGNORE MSG
    ?
    an ignored diagnostic
    """

    assert [
             %{line: 2, filter: "if", expected: {:compile_error, diagnostic}},
             %{line: 8, filter: "?", expected: {:compile_error, :any}}
           ] = Fixtures.parse!(fixture, "fixture.test")

    assert diagnostic == "jq: error: unexpected end of file\n    if\n      ^"
  end

  test "native failures retain details and are checked against the summary" do
    suite = %{name: "example.test", cases: [%{line: 1}, %{line: 5}]}

    output = """
    Test #1: '.' at line number 1
    Test #2: '.' at line number 5
    *** Expected 3, but got 4 for test at line number 7: .
    1 of 2 tests passed (0 malformed, 0 skipped)
    """

    assert [
             {"example.test:1", :pass},
             {"example.test:5", {:fail, "*** Expected 3, but got 4 for test at line number 7: ."}}
           ] = Reference.fixture_results(suite, output, 1)

    assert_raise Mix.Error, ~r/unexpected jq-1\.8\.2 report/, fn ->
      Reference.fixture_results(suite, output, 0)
    end

    assert_raise Mix.Error, ~r/unexpected jq-1\.8\.2 report/, fn ->
      Reference.fixture_results(%{suite | cases: [%{line: 2}]}, output, 1)
    end
  end

  test "supplemental comparison checks ordered outputs and error details" do
    test_case = %{outputs: [1, 2, nil], status: 5, stderr: ~r/boom/}
    actual = %{outputs: [1, 2, nil], status: 5, stderr: "boom"}
    assert Supplemental.result(test_case, actual) == :pass
    assert {:fail, _} = Supplemental.result(test_case, %{actual | outputs: [2, 1, nil]})
    assert {:fail, _} = Supplemental.result(test_case, %{actual | status: 0})
    assert {:fail, _} = Supplemental.result(test_case, %{actual | stderr: ""})
  end

  test "the report counts all results and fails for a mismatch" do
    results = [{"pass", :pass}, {"fail", {:fail, "mismatch"}}, {"skip", {:skip, "unsupported"}}]

    assert Report.print([{"suite", results}], Mix.Shell.Process) == :error
    assert_receive {:mix_shell, :error, ["  FAIL fail\n    mismatch"]}
    assert_receive {:mix_shell, :info, ["  SKIP skip\n    unsupported"]}
    assert_receive {:mix_shell, :info, ["Total  1 passed, 1 failed, 1 skipped"]}
  end
end
