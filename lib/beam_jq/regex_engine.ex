defmodule BeamJQ.RegexEngine do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  alias BeamJQ.{Object, RuntimeError, Value}

  @flags ~c"gixmspln"
  @compile_options [:unicode, :ucp, :dupnames]
  @max_cache_key_bytes 8192
  @group_tokens ~r/\\Q.*?\\E|\\.|\[(?:\\.|[^\]\\])*\]|\(\?#[^)]*\)|\(\?<([^>=!]+)>|\(\x27([^\x27]+)\x27|\((?!\?)/s
  @extended_tokens Regex.compile!("#[^\n]*|" <> Regex.source(@group_tokens), "s")
  @escape_tokens ~r/\\Q.*?\\E|\\[pP]\{[^}]+\}|\\./s
  @parentheses ~r/\\Q.*?\\E|\\.|\[(?:\\.|[^\]\\])*\]|\(\?#[^)]*\)|\(\?<=|\(\?~(?!\|)|[()]/s
  @extended_parentheses Regex.compile!("#[^\n]*|" <> Regex.source(@parentheses), "s")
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

  @typep prepared :: %{
           compiled: :re.mp(),
           predicate: (binary() -> boolean()) | nil,
           continuation: {binary(), :re.compile_options(), [non_neg_integer()]},
           names: [binary() | nil],
           run: [:notempty],
           longest?: boolean(),
           global?: boolean()
         }
  @opaque preparation :: {:ok, prepared()} | {:error, RuntimeError.t()}

  # Keep errors as data until the call is reached and its subject has been checked.
  @spec prepare(binary(), binary() | nil) :: preparation()
  def prepare(pattern, flags) do
    flags = flags || ""

    with {:ok, options, run, longest?, global?} <- regex_options(flags),
         translated = translate(pattern, options),
         {:ok, compiled} <- compile(translated, options) do
      positions =
        if String.contains?(translated, "(?<="),
          do: lookbehind_ends(translated, options),
          else: []

      names = if String.contains?(pattern, "("), do: capture_names(pattern, options), else: []

      {:ok,
       %{
         compiled: compiled,
         predicate: predicate(pattern, flags),
         continuation: {translated, options, positions},
         names: names,
         run: run,
         longest?: longest?,
         global?: global?
       }}
    end
  end

  def run(string, _preparation, _test?) when not is_binary(string), do: subject_error(string)
  def run(_string, {:error, _} = error, _test?), do: error

  def run(string, {:ok, %{predicate: predicate} = regex}, true)
      when is_function(predicate) and byte_size(string) <= 128 do
    # Delegate invalid UTF-8 and the final newline exception of $ to OTP.
    if valid_subject?(string) and (string == "" or :binary.last(string) != ?\n),
      do: {:ok, predicate.(string)},
      else: boolean_match(string, regex)
  end

  def run(string, {:ok, %{longest?: false} = regex}, true), do: boolean_match(string, regex)

  def run(string, {:ok, regex}, test?) do
    {pattern, options, _positions} = regex.continuation
    longest = if regex.longest?, do: longest_patterns(string, pattern, options), else: []
    search = Map.put(regex, :longest, longest)
    global? = regex.global? and not test?

    with {:ok, matches} <- collect_matches(string, search, regex.run, global?, 0, []) do
      if test?,
        do: {:ok, matches != []},
        else: {:ok, {:array, Enum.map(matches, &match_object(string, &1, regex.names))}}
    end
  end

  defp boolean_match(string, regex) do
    case :re.run(string, regex.compiled, [{:capture, :none}, :report_errors | regex.run]) do
      :match -> {:ok, true}
      :nomatch -> {:ok, false}
      {:error, reason} -> regex_error(to_string(reason))
    end
  end

  # Dynamic arguments still run on every call. Keep only the last successful
  # preparation, and avoid retaining large input binaries through small slices.
  def run_cached(string, pattern, flags, test?, {pattern, flags, prepared} = cache),
    do: {run(string, prepared, test?), cache}

  def run_cached(string, pattern, flags, test?, cache) do
    with :ok <- validate(string, pattern, flags),
         {:ok, _} = prepared <- prepare(pattern, flags) do
      next =
        if :binary.referenced_byte_size(pattern) + :binary.referenced_byte_size(flags || "") <=
             @max_cache_key_bytes,
           do: {pattern, flags, prepared},
           else: cache

      {run(string, prepared, test?), next}
    else
      {:error, _} = error -> {error, cache}
    end
  end

  # Only recognize a small grammar after successful compilation. No escapes,
  # flags or captures. The range consumes ASCII bytes and must end the subject.
  @simple ~r/\A(\^?)([a-zA-Z0-9_ :\/-]+)(\[[a-zA-Z0-9]-[a-zA-Z0-9]\]\+)?(\$?)\z/
  defp predicate(pattern, "") when byte_size(pattern) <= 128 do
    case Regex.run(@simple, pattern, capture: :all_but_first) do
      ["", text, "", ""] ->
        needle = :binary.compile_pattern(text)
        &(:binary.match(&1, needle) != :nomatch)

      ["^", text, "", ""] ->
        &prefix?(&1, text, byte_size(text))

      ["^", text, "", "$"] ->
        &(&1 == text)

      ["^", text, <<?[, lo, ?-, hi, ?], ?+>>, "$"] ->
        &range_suffix?(&1, text, byte_size(text), lo, hi)

      _ ->
        nil
    end
  end

  defp predicate(_, _), do: nil

  defp prefix?(string, prefix, size),
    do: byte_size(string) >= size and binary_part(string, 0, size) == prefix

  # Scan short binaries without allocating a list or slicing the subject.
  defp valid_subject?(<<>>), do: true
  defp valid_subject?(<<_::utf8, tail::binary>>), do: valid_subject?(tail)
  defp valid_subject?(_), do: false

  defp range_suffix?(string, prefix, size, lo, hi) do
    byte_size(string) > size and prefix?(string, prefix, size) and
      in_range?(string, size, lo, hi)
  end

  defp in_range?(s, i, _, _) when byte_size(s) == i, do: true

  defp in_range?(s, i, lo, hi) do
    c = :binary.at(s, i)
    c >= lo and c <= hi and in_range?(s, i + 1, lo, hi)
  end

  defp translate(pattern, options) do
    escaped =
      if String.contains?(pattern, "\\"),
        do: Regex.replace(@escape_tokens, pattern, &translate_escape/1) |> translate_boundaries(),
        else: pattern

    if String.contains?(escaped, "(?~"), do: translate_absent(escaped, options), else: escaped
  end

  # OTP 27's PCRE excludes combining marks and connector punctuation from
  # word boundaries. Leave backspace in character classes and quoted text alone.
  if String.to_integer(System.otp_release()) < 28 do
    @boundary_tokens ~r/\\Q.*?(?:\\E|\z)|\[(?:\\.|[^\]\\])*\]|\\./s
    @word ~S"[\w\p{M}\p{Pc}]"

    defp translate_boundaries(pattern) do
      Regex.replace(@boundary_tokens, pattern, fn
        "\\b" -> "(?(?<!#{@word})(?=#{@word})|(?!#{@word}))"
        "\\B" -> "(?(?<!#{@word})(?!#{@word})|(?=#{@word}))"
        token -> token
      end)
    end
  else
    defp translate_boundaries(pattern), do: pattern
  end

  defverified translate_escape(<<"\\", kind, "{Word}">>) when kind in [?p, ?P],
    do: <<"\\", kind, "{Xwd}">>

  defverified translate_escape(escape), do: escape

  defp subject_error(string),
    do: {:error, RuntimeError.invalid_type(string, "cannot be matched, as it is not a string")}

  defp validate(string, pattern, flags)
       when is_binary(string) and is_binary(pattern) and (is_binary(flags) or is_nil(flags)),
       do: :ok

  defp validate(string, _pattern, _flags) when not is_binary(string), do: subject_error(string)

  defp validate(_string, pattern, _flags) when not is_binary(pattern),
    do: {:error, RuntimeError.invalid_type(pattern, "is not a string")}

  defp validate(_string, _pattern, flags),
    do: {:error, RuntimeError.invalid_type(flags, "is not a string")}

  defp regex_options(""), do: {:ok, @compile_options, [], false, false}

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

  defverified compile_option(?i), do: [:caseless]
  defverified compile_option(?x), do: [:extended]
  defverified compile_option(flag) when flag in [?m, ?p], do: [:dotall]
  defverified compile_option(_flag), do: []

  defp compile(pattern, options) do
    case :re.compile(pattern, options) do
      {:ok, compiled} -> {:ok, compiled}
      {:error, {reason, _offset}} -> regex_error(Map.get(@diagnostics, reason, to_string(reason)))
    end
  end

  defp collect_matches(string, _search, _run, _global?, offset, matches)
       when offset > byte_size(string),
       do: {:ok, Enum.reverse(matches)}

  defp collect_matches(string, search, run, global?, offset, matches) do
    case next_match(string, search, run, offset) do
      {:ok, {start, length, _captures} = found} ->
        next = next_offset(string, global?, start, length)
        collect_matches(string, search, run, global?, next, [found | matches])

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

  defverified next_offset(string, false, _start, _length), do: byte_size(string) + 1

  defverified next_offset(_string, true, start, 0), do: start + 1
  defverified next_offset(_string, true, start, length), do: start + length

  defp next_match(string, search, run, offset) do
    if continuation?(string, offset) do
      match_continuation(string, search, run, offset)
    else
      with {:ok, first} <- match(string, search.compiled, run, offset),
           do: longest_match(string, search.longest, run, offset, first)
    end
  end

  # jq advances one byte after an empty match. PCRE starts on a character
  # boundary. Make the continuation bytes available as individual codepoints
  # while retaining the preceding character for lookbehind and word boundaries.
  defp match_continuation(string, search, run, offset) do
    following = next_boundary(string, offset)
    size = following - offset
    prefix = binary_part(string, 0, following)
    suffix = binary_part(string, following, byte_size(string) - following)
    fragments = for <<byte <- binary_part(string, offset, size)>>, into: "", do: <<byte::utf8>>

    compiled = continuation_pattern(search, suffix, size)

    case match(prefix <> fragments <> suffix, compiled, [:anchored | run], following) do
      {:ok, {start, length, captures}} ->
        position = &original_position(&1, following, size)
        {start, length} = original_range({start, length}, position, following)
        {:ok, {start, length, Enum.map(captures, &original_range(&1, position, following))}}

      :nomatch ->
        next_match(string, search, run, offset + 1)

      {:error, _reason} = error ->
        error
    end
  end

  defp original_range({start, length} = range, _position, boundary)
       when start < boundary and start + length <= boundary,
       do: range

  defp original_range({start, length}, position, _boundary),
    do: {position.(start), position.(start + length) - position.(start)}

  defp original_position(position, following, _size) when position < following, do: position

  defp original_position(position, following, size) when position < following + 2 * size,
    do: following - size + div(position - following, 2)

  defp original_position(position, _following, size), do: position - 2 * size

  defp continuation?(string, offset),
    do: offset < byte_size(string) and :binary.at(string, offset) in 0x80..0xBF

  defverified next_boundary(string, offset) do
    if continuation?(string, offset), do: next_boundary(string, offset + 1), else: offset
  end

  defp lookbehind_ends(pattern, options) do
    {_, positions} =
      pattern
      |> parentheses(options)
      |> Enum.reduce({[], []}, fn {token, offset}, state ->
        group_token(token, offset + byte_size(token), state)
      end)

    Enum.reverse(positions)
  end

  defp group_token("(?<=", _position, {groups, ends}), do: {[true | groups], ends}
  defp group_token("(", _position, {groups, ends}), do: {[false | groups], ends}
  defp group_token(")", position, {[true | groups], ends}), do: {groups, [position | ends]}
  defp group_token(")", _position, {[false | groups], ends}), do: {groups, ends}
  defp group_token(_token, _position, state), do: state

  defp parentheses(pattern, options) do
    tokens = if :extended in options, do: @extended_parentheses, else: @parentheses

    for [{offset, size}] <- Regex.scan(tokens, pattern, capture: :first, return: :index),
        do: {binary_part(pattern, offset, size), offset}
  end

  defp translate_absent(pattern, options) do
    {_, replacements} =
      pattern
      |> parentheses(options)
      |> Enum.reduce({[], []}, &absent_token/2)

    {chunks, offset} =
      replacements
      |> Enum.reverse()
      |> Enum.map_reduce(0, fn {start, width, text}, previous ->
        {[binary_part(pattern, previous, start - previous), text], start + width}
      end)

    IO.iodata_to_binary([chunks, binary_part(pattern, offset, byte_size(pattern) - offset)])
  end

  # An absent repeater consumes characters only while its subexpression fails.
  defp absent_token({"(?~", offset}, {groups, edits}),
    do: {[true | groups], [{offset, 3, "(?:(?!(?:"} | edits]}

  defp absent_token({")", offset}, {[true | groups], edits}),
    do: {groups, [{offset, 1, "))[\\s\\S])*"} | edits]}

  defp absent_token({token, _offset}, {groups, edits}) when token in ["(", "(?<="],
    do: {[false | groups], edits}

  defp absent_token({")", _offset}, {[false | groups], edits}), do: {groups, edits}
  defp absent_token(_token, state), do: state

  defp continuation_pattern(%{compiled: compiled, continuation: {_, _, []}}, _suffix, _size),
    do: compiled

  defp continuation_pattern(search, suffix, size) do
    {pattern, options, positions} = search.continuation
    {:ok, {:number, remaining}} = Value.length(suffix)

    # Oniguruma advances to the end of the current character when a positive
    # lookbehind succeeds from a continuation byte. Only consume the fragments
    # when the assertion runs at the synthetic starting position.
    advance = [
      "(?(?=",
      any_characters(remaining + size),
      "\\z)",
      any_characters(size),
      ")"
    ]

    {chunks, offset} =
      Enum.map_reduce(positions, 0, fn position, previous ->
        {[binary_part(pattern, previous, position - previous), advance], position}
      end)

    translated =
      IO.iodata_to_binary([chunks, binary_part(pattern, offset, byte_size(pattern) - offset)])

    case compile(translated, options) do
      {:ok, compiled} -> compiled
      {:error, _reason} -> search.compiled
    end
  end

  defp any_characters(count) do
    [
      List.duplicate("[\\s\\S]{65535}", div(count, 65_535)),
      "[\\s\\S]{",
      Integer.to_string(rem(count, 65_535)),
      "}"
    ]
  end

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
      suffix = any_characters(remaining)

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

  defp capture_names(pattern, options) do
    tokens = if :extended in options, do: @extended_tokens, else: @group_tokens

    for [<<"(", _::binary>> = group | names] <- Regex.scan(tokens, pattern),
        not String.starts_with?(group, "(?#") do
      Enum.find(names, &(&1 != ""))
    end
  end

  defp match_object(string, {start, length, ranges}, names) do
    offset = match_offset(string, start, length)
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
    offset = match_offset(string, start, length)
    if length == 0, do: empty_capture(offset), else: matched_value(string, start, length, offset)
  end

  defp empty_capture(offset) do
    %Object{}
    |> Object.put("offset", {:number, offset})
    |> Object.put("string", "")
    |> Object.put("length", {:number, 0})
  end

  defp matched_value(string, start, length, offset) do
    content = string |> binary_part(start, length) |> String.replace_invalid()
    characters = if length == 0, do: 0, else: codepoint_offset(string, start + length) - offset

    %Object{}
    |> Object.put("offset", {:number, offset})
    |> Object.put("length", {:number, characters})
    |> Object.put("string", content)
  end

  defp match_offset(string, start, length) do
    if length != 0 and continuation?(string, start),
      do: 0,
      else: codepoint_offset(string, start)
  end

  defp codepoint_offset(string, position) do
    {:ok, {:number, offset}} =
      Value.length(binary_part(string, 0, next_boundary(string, position)))

    offset
  end

  defp regex_error(reason), do: {:error, RuntimeError.from_value("Regex failure: " <> reason)}
end
