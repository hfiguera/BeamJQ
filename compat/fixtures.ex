defmodule BeamJQ.Compatibility.Fixtures do
  @moduledoc false

  @files ~w(base64.test jq.test man.test manonig.test onig.test optional.test uri.test)
  @failure_markers %{"%%FAIL" => :exact, "%%FAIL IGNORE MSG" => :any}

  def load!(source) do
    Enum.map(@files, fn file ->
      name = Path.join("tests", file)
      path = Path.join(source, name)
      %{name: name, path: path, cases: parse!(File.read!(path), name)}
    end)
  end

  def parse!(content, name) do
    content
    |> String.split("\n")
    |> Enum.with_index(1)
    |> parse_cases(name, [])
    |> Enum.reverse()
  end

  defp parse_cases([], _name, cases), do: cases

  defp parse_cases([{line, number} | rest], name, cases) do
    cond do
      separator?(line) ->
        parse_cases(rest, name, cases)

      mode = @failure_markers[line] ->
        {case_data, rest} = compile_failure!(rest, name, number, mode)
        parse_cases(rest, name, [case_data | cases])

      true ->
        {case_data, rest} = output_case!(rest, name, number, line)
        parse_cases(rest, name, [case_data | cases])
    end
  end

  defp compile_failure!([{filter, line} | rest], name, marker_line, mode) do
    if separator?(filter) do
      raise ArgumentError, "#{name}:#{marker_line}: missing filter after compile failure marker"
    end

    {diagnostics, rest} = take_body(rest)

    expectation =
      case mode do
        :exact -> {:compile_error, Enum.join(diagnostics, "\n")}
        :any -> {:compile_error, :any}
      end

    {%{line: line, filter: filter, inputs: [], expected: expectation}, rest}
  end

  defp compile_failure!([], name, line, _mode) do
    raise ArgumentError, "#{name}:#{line}: missing filter after compile failure marker"
  end

  defp output_case!([{input, _} | rest], name, line, filter) do
    if separator?(input) do
      raise ArgumentError, "#{name}:#{line}: missing input after filter"
    end

    {outputs, rest} = take_body(rest)
    {%{line: line, filter: filter, inputs: [input], expected: {:outputs, outputs}}, rest}
  end

  defp output_case!([], name, line, _filter) do
    raise ArgumentError, "#{name}:#{line}: missing input after filter"
  end

  defp take_body(lines) do
    {body, rest} = Enum.split_while(lines, fn {line, _} -> not separator?(line) end)
    {Enum.map(body, &elem(&1, 0)), rest}
  end

  defp separator?(line) do
    case Regex.replace(~r/^[ \t]+/, line, "") do
      "" -> true
      <<"#", _::binary>> -> true
      _ -> false
    end
  end
end
