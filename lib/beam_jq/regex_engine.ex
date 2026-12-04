defmodule BeamJQ.RegexEngine do
  @moduledoc false

  alias BeamJQ.{Object, Operators, Path, RuntimeError, Value}

  @flags ~c"gixmspln"
  @compile_options [:unicode, :ucp, :dupnames]
  @group_tokens ~r/\\Q.*?\\E|\\.|\[(?:\\.|[^\]\\])*\]|\(\?#[^)]*\)|\(\?<([^>=!]+)>|\(\x27([^\x27]+)\x27|\((?!\?)/s
  @extended_tokens Regex.compile!("#[^\n]*|" <> Regex.source(@group_tokens), "s")
  @diagnostics %{
    ~c"missing terminating ] for character class" => "premature end of char-class",
    ~c"missing closing parenthesis" => "end pattern with unmatched parenthesis",
    ~c"unmatched closing parenthesis" => "unmatched close parenthesis",
    ~c"quantifier does not follow a repeatable item" =>
      "target of repeat operator is not specified",
    ~c"numbers out of order in {} quantifier" => "upper is smaller than lower in repeat range",
    ~c"unrecognized character after (? or (?-" => "undefined group option",
    ~c"\\ at end of pattern" => "end pattern at escape",
    ~c"range out of order in character class" => "empty range in char class"
  }

  def split(string, pattern, flags) do
    with {:ok, flags} <- Operators.binary(:add, flags, "g"),
         {:ok, matches} <- find(string, pattern, flags, false) do
      {:ok, {:array, parts(string, matches, 0, [])}, first_slice(string, matches)}
    end
  end

  def run(string, pattern, flags, test?) do
    with {:ok, matches} <- find(string, pattern, flags, test?) do
      {:ok, match_result(string, pattern, flags, test?, matches)}
    end
  end

  defp find(string, pattern, flags, test?) do
    with :ok <- validate(string, pattern, flags),
         {:ok, options, run, longest?, global?} <- regex_options(flags || ""),
         {:ok, compiled} <- compile(pattern, options) do
      matches(string, pattern, compiled, options, run, longest?, global? and not test?)
    end
  end

  defp validate(string, pattern, flags)
       when is_binary(string) and is_binary(pattern) and (is_binary(flags) or is_nil(flags)),
       do: :ok

  defp validate(string, _pattern, _flags) when not is_binary(string),
    do: {:error, RuntimeError.invalid_type(string, "cannot be matched, as it is not a string")}

  defp validate(_string, pattern, _flags) when not is_binary(pattern),
    do: {:error, RuntimeError.invalid_type(pattern, "is not a string")}

  defp validate(_string, _pattern, flags),
    do: {:error, RuntimeError.invalid_type(flags, "is not a string")}

  defp regex_options(flags) do
    chars = String.to_charlist(flags)

    if Enum.all?(chars, &(&1 in @flags)) do
      options = @compile_options ++ Enum.flat_map(chars, &compile_option/1)
      run = if ?n in chars, do: [:notempty], else: []
      {:ok, Enum.uniq(options), run, ?l in chars, ?g in chars}
    else
      {:error, RuntimeError.from_value(flags <> " is not a valid modifier string")}
    end
  end

  defp compile_option(?i), do: [:caseless]
  defp compile_option(?x), do: [:extended]
  defp compile_option(flag) when flag in [?m, ?p], do: [:dotall]
  defp compile_option(_flag), do: []

  defp compile(pattern, options) do
    case :re.compile(pattern, options) do
      {:ok, compiled} -> {:ok, compiled}
      {:error, {reason, _offset}} -> regex_error(Map.get(@diagnostics, reason, to_string(reason)))
    end
  end

  defp matches(string, "", _compiled, _options, run, _longest?, true) do
    if :notempty in run do
      {:ok, []}
    else
      # jq resumes after a zero-width match one byte later, even inside a codepoint.
      {matches, _offset} =
        Enum.reduce(String.codepoints(string), {[{0, 0, []}], 0}, fn point, {matches, offset} ->
          width = byte_size(point)
          next = offset + width
          {List.duplicate({next, 0, []}, width) ++ matches, next}
        end)

      {:ok, Enum.reverse(matches)}
    end
  end

  defp matches(string, pattern, compiled, options, run, longest?, global?) do
    search =
      if longest?,
        do: {compiled, longest_patterns(string, pattern, options)},
        else: {compiled, []}

    collect_matches(string, search, run, global?, 0, [])
  end

  defp collect_matches(string, _search, _run, _global?, offset, matches)
       when offset > byte_size(string),
       do: {:ok, Enum.reverse(matches)}

  defp collect_matches(string, {compiled, patterns} = search, run, global?, offset, matches) do
    case match(string, compiled, run, offset) do
      {:ok, first} ->
        with {:ok, {start, length, _captures} = found} <-
               longest_match(string, patterns, run, offset, first) do
          next = next_offset(string, global?, start, length)
          collect_matches(string, search, run, global?, next, [found | matches])
        end

      :nomatch ->
        {:ok, Enum.reverse(matches)}

      {:error, _} = error ->
        error
    end
  end

  defp match(string, compiled, run, offset) do
    case :re.run(string, compiled, [
           {:offset, offset},
           {:capture, :all, :index},
           :report_errors | run
         ]) do
      {:match, [{start, length} | captures]} -> {:ok, {start, length, captures}}
      :nomatch -> :nomatch
      {:error, reason} -> regex_error(to_string(reason))
    end
  end

  defp next_offset(string, false, _start, _length), do: byte_size(string) + 1

  defp next_offset(string, true, start, 0) when start < byte_size(string) do
    <<_::binary-size(^start), codepoint::utf8, _rest::binary>> = string
    start + byte_size(<<codepoint::utf8>>)
  end

  defp next_offset(_string, true, start, 0), do: start + 1
  defp next_offset(_string, true, start, length), do: start + length

  defp longest_patterns(string, pattern, options) do
    points = String.codepoints(string)
    suffix_length = length(points)
    line_break = if :extended in options, do: "\n", else: ""

    {ends, _offset, _suffix_length} =
      Enum.reduce(points, {[{0, suffix_length}], 0, suffix_length}, fn point,
                                                                       {ends, offset, remaining} ->
        next = offset + byte_size(point)
        {[{next, remaining - 1} | ends], next, remaining - 1}
      end)

    Enum.map(ends, fn {offset, remaining} ->
      suffix = [
        List.duplicate("[\\s\\S]{65535}", div(remaining, 65_535)),
        "[\\s\\S]{",
        Integer.to_string(rem(remaining, 65_535)),
        "}"
      ]

      {offset, ["(?:", pattern, line_break, ")(?=", suffix, "\\z)"], options}
    end)
  end

  defp longest_match(_string, [], _run, _offset, best), do: {:ok, best}

  defp longest_match(string, patterns, run, offset, {first_start, _, _} = first) do
    Enum.reduce_while(patterns, {:ok, first}, fn {ending, _, _} = candidate,
                                                 {:ok, {_, size, _} = best} ->
      # Once an end can no longer improve the best length, shorter ends cannot either.
      if ending - first_start < size do
        {:halt, {:ok, best}}
      else
        prefer_longer_match(string, candidate, run, offset, best)
      end
    end)
  end

  defp prefer_longer_match(
         string,
         {_ending, pattern, options},
         run,
         offset,
         {best_start, size, _captures} = best
       ) do
    result =
      with {:ok, compiled} <- compile(IO.iodata_to_binary(pattern), options),
           do: match(string, compiled, run, offset)

    case result do
      {:ok, {start, length, _captures} = candidate}
      when {-length, start} < {-size, best_start} ->
        {:cont, {:ok, candidate}}

      {:error, _} = error ->
        {:halt, error}

      _ ->
        {:cont, {:ok, best}}
    end
  end

  defp parts(string, [], offset, pieces) do
    Enum.reverse([binary_part(string, offset, byte_size(string) - offset) | pieces])
  end

  defp parts(string, [{start, length, _captures} | rest], offset, pieces) do
    parts(string, rest, start + length, [binary_part(string, offset, start - offset) | pieces])
  end

  defp first_slice(_string, []), do: Object.put(Path.slice_key(nil, nil), "next", nil)

  defp first_slice(string, [{start, length, _captures} | _]) do
    {:ok, first} = Value.length(binary_part(string, 0, start))
    {:ok, next} = Value.length(binary_part(string, 0, start + length))
    Object.put(Path.slice_key(nil, first), "next", next)
  end

  defp match_result(_string, _pattern, _flags, true, matches), do: matches != []

  defp match_result(string, pattern, flags, false, matches) do
    names = capture_names(pattern, flags || "")
    {:array, Enum.map(matches, &match_object(string, &1, names))}
  end

  defp capture_names(pattern, flags) do
    tokens = if String.contains?(flags, "x"), do: @extended_tokens, else: @group_tokens

    for [<<"(", _::binary>> = group | names] <- Regex.scan(tokens, pattern),
        not String.starts_with?(group, "(?#") do
      Enum.find(names, &(&1 != ""))
    end
  end

  defp match_object(string, {start, length, ranges}, names) do
    {:ok, offset} = Value.length(binary_part(string, 0, start))
    count = max(length(names), length(ranges))
    ranges = ranges ++ List.duplicate({-1, 0}, count - length(ranges))
    names = names ++ List.duplicate(nil, count - length(names))

    captures =
      Enum.zip_with(ranges, names, fn range, name ->
        capture_object(string, length, offset, range) |> Object.put("name", name)
      end)

    string |> matched_value(start, length, offset) |> Object.put("captures", {:array, captures})
  end

  defp capture_object(_string, _length, _offset, {-1, _}) do
    %Object{}
    |> Object.put("offset", {:number, -1})
    |> Object.put("string", nil)
    |> Object.put("length", {:number, 0})
  end

  defp capture_object(_string, 0, offset, _range), do: empty_capture(offset)

  defp capture_object(string, _length, _offset, {start, length}) do
    {:ok, offset} = Value.length(binary_part(string, 0, start))
    if length == 0, do: empty_capture(offset), else: matched_value(string, start, length, offset)
  end

  defp empty_capture(offset) do
    %Object{}
    |> Object.put("offset", offset)
    |> Object.put("string", "")
    |> Object.put("length", {:number, 0})
  end

  defp matched_value(string, start, length, offset) do
    content = binary_part(string, start, length)
    {:ok, length} = Value.length(content)

    %Object{}
    |> Object.put("offset", offset)
    |> Object.put("length", length)
    |> Object.put("string", content)
  end

  defp regex_error(reason), do: {:error, RuntimeError.from_value("Regex failure: " <> reason)}
end
