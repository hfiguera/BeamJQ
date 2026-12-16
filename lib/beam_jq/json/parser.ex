defmodule BeamJQ.JSON.Parser do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  alias BeamJQ.{Decimal, Object}

  @max_depth 10_000
  @delimiters [32, 9, 13, 10, ?", ?[, ?], ?{, ?}, ?,, ?:]
  @escapes %{?" => ?", ?\\ => ?\\, ?/ => ?/, ?b => 8, ?f => 12, ?n => 10, ?r => 13, ?t => 9}

  defstruct line: 1, column: 0, stack: [], depth: 0, pending: :unset, result: :unset, many: nil

  def decode(source), do: decode(source, %__MODULE__{})
  def decode_many(source), do: decode(source, %__MODULE__{many: []})

  defp decode(source, state) do
    source |> strip_bom() |> scan(state)
  catch
    {:json_error, message} ->
      {:error, "#{message} (while parsing '#{before_null(source)}')"}
  end

  defverified strip_bom(<<0xEF, 0xBB, 0xBF, rest::binary>>), do: rest
  defverified strip_bom(prefix) when prefix in [<<0xEF>>, <<0xEF, 0xBB>>], do: ""
  defverified strip_bom(<<0xEF, _rest::binary>>), do: fail("Malformed BOM")
  defverified strip_bom(source), do: source

  defp scan("", %{depth: depth} = state) when depth > 0,
    do: fail_at("Unfinished JSON term", state, true)

  defp scan("", %{many: many}) when is_list(many), do: {:ok, {:array, Enum.reverse(many)}}
  defp scan("", %{result: :unset}), do: fail("Expected JSON value")
  defp scan("", %{result: result}), do: {:ok, result}

  defp scan(<<char, rest::binary>>, state) when char in [32, 9, 13, 10],
    do: scan(rest, advance(state, char))

  defp scan(<<char, rest::binary>>, state) when char in [?[, ?], ?{, ?}, ?,, ?:],
    do: scan(rest, structure(char, advance(state, char)))

  defp scan(<<?", tail::binary>> = source, state) do
    case quoted_length(tail, 0, :plain) do
      {:plain, size} ->
        <<value::binary-size(^size), ?", rest::binary>> = tail
        plain_string(rest, value, state.column + size + 2, state)

      {:escaped, size} ->
        # jq reports malformed escapes and control bytes at the closing quote.
        length = size + 2
        <<quoted::binary-size(^length), rest::binary>> = source
        state = advance_string(state, quoted)
        scan(rest, put_value(state, read_string(quoted, state), state, false))

      :unfinished ->
        fail_at("Unfinished string", advance_string(state, source), true)
    end
  end

  defp scan(source, state) do
    size = literal_length(source, 0)
    <<literal::binary-size(^size), rest::binary>> = source
    state = %{state | column: state.column + size}
    {position, eof?} = literal_position(state, rest)
    value = read_literal(literal, position, eof?)
    scan(rest, put_literal(state, value, rest, position, eof?))
  end

  # A quoted key immediately followed by a colon can push its frame in
  # one update. Whitespace and misplaced keys still use the full parser.
  defp plain_string(
         <<?:, rest::binary>>,
         key,
         column,
         %{pending: :unset, stack: [{:object, _} | _]} = state
       ) do
    scan(rest, %{
      state
      | column: column + 1,
        stack: [{:key, key} | state.stack],
        depth: state.depth + 1
    })
  end

  defp plain_string(rest, value, column, %{pending: :unset, depth: depth} = state) when depth > 0,
    do: scan(rest, %{state | pending: value, column: column})

  defp plain_string(rest, value, column, state) do
    state = %{state | column: column}
    scan(rest, put_value(state, value, state, false))
  end

  defp literal_length(<<char, rest::binary>>, size) when char not in @delimiters,
    do: literal_length(rest, size + 1)

  defp literal_length(_, size), do: size

  # Count bytes in one pass. Plain strings have no line breaks or escapes,
  # so their contents can be sliced directly from the input.
  defguardp plain?(c) when c >= 32 and c not in [?", ?\\]

  defp quoted_length(<<a, b, c, d, rest::binary>>, size, kind)
       when plain?(a) and plain?(b) and plain?(c) and plain?(d),
       do: quoted_length(rest, size + 4, kind)

  defp quoted_length(<<?", _::binary>>, size, kind), do: {kind, size}

  defp quoted_length(<<?\\, _, rest::binary>>, size, _),
    do: quoted_length(rest, size + 2, :escaped)

  defp quoted_length(<<char, rest::binary>>, size, _) when char < 32,
    do: quoted_length(rest, size + 1, :escaped)

  defp quoted_length(<<_, rest::binary>>, size, kind),
    do: quoted_length(rest, size + 1, kind)

  defp quoted_length("", _, _), do: :unfinished

  # jq finishes a literal when it reaches the next delimiter or EOF.
  defp literal_position(state, <<char, _rest::binary>>), do: {advance(state, char), false}
  defp literal_position(state, ""), do: {state, true}

  defp put_literal(%{depth: 0, result: first}, _value, <<char, _::binary>>, position, false)
       when first != :unset and char in [?[, ?], ?{, ?}, ?,, ?:] do
    # jq still checks the delimiter that finished the second literal.
    structure(char, position)
    fail("Unexpected extra JSON values")
  end

  defp put_literal(state, value, _rest, position, eof?),
    do: put_value(state, value, position, eof?)

  defp read_literal("true", _position, _eof?), do: true
  defp read_literal("false", _position, _eof?), do: false
  defp read_literal("null", _position, _eof?), do: nil

  defp read_literal(<<char, _::binary>>, position, eof?) when char in [?t, ?f],
    do: fail_at("Invalid literal", position, eof?)

  defp read_literal(<<"nu", _::binary>>, position, eof?),
    do: fail_at("Invalid literal", position, eof?)

  defp read_literal(<<?', _::binary>>, position, eof?),
    do: fail_at(~S|Invalid string literal; expected ", but got '|, position, eof?)

  defp read_literal(literal, position, eof?) do
    case Decimal.parse_literal(before_null(literal)) do
      {:ok, value} -> value
      :error -> fail_at("Invalid numeric literal", position, eof?)
    end
  end

  defp structure(char, state) when char in [?[, ?{], do: open(char, state)
  defp structure(?:, state), do: read_key(state)
  defp structure(?,, state), do: append(state)
  defp structure(?], state), do: close_array(state)
  defp structure(?}, state), do: close_object(state)

  defp open(_char, %{depth: depth} = state) when depth >= @max_depth,
    do: fail_at("Exceeds depth limit for parsing", state)

  defp open(?[, %{pending: :unset} = state), do: push(state, {:array, []})
  defp open(?{, %{pending: :unset} = state), do: push(state, {:object, %Object{}})
  defp open(_char, state), do: fail_at("Expected separator between values", state)

  defp read_key(%{pending: :unset} = state),
    do: fail_at("Expected string key before ':'", state)

  defp read_key(%{stack: [{:object, _} | _], pending: key} = state) when is_binary(key),
    do: push(%{state | pending: :unset}, {:key, key})

  defp read_key(%{stack: [{:object, _} | _]} = state),
    do: fail_at("Object keys must be strings", state)

  defp read_key(state), do: fail_at("':' not as part of an object", state)

  defp append(%{pending: :unset} = state), do: fail_at("Expected value before ','", state)

  defp append(%{stack: [{:array, items} | rest], pending: item} = state) do
    %{state | stack: [{:array, [item | items]} | rest], pending: :unset}
  end

  defp append(%{stack: [{:key, key}, {:object, object} | rest], pending: item} = state) do
    %{
      state
      | stack: [{:object, Object.put(object, key, item)} | rest],
        depth: state.depth - 1,
        pending: :unset
    }
  end

  defp append(state), do: fail_at("Objects must consist of key:value pairs", state)

  defp close_array(%{stack: [{:array, []} | rest], pending: :unset} = state),
    do: close(state, rest, 1, {:array, []})

  defp close_array(%{stack: [{:array, _} | _], pending: :unset} = state),
    do: fail_at("Expected another array element", state)

  defp close_array(%{stack: [{:array, items} | rest], pending: item} = state),
    do: close(state, rest, 1, {:array, Enum.reverse([item | items])})

  defp close_array(state), do: fail_at("Unmatched ']'", state)

  defp close_object(
         %{stack: [{:object, %Object{reverse_keys: []} = object} | rest], pending: :unset} = state
       ),
       do: close(state, rest, 1, object)

  defp close_object(%{stack: [{:object, _} | _], pending: :unset} = state),
    do: fail_at("Expected another key-value pair", state)

  defp close_object(%{pending: :unset} = state), do: fail_at("Unmatched '}'", state)

  defp close_object(%{stack: [{:key, key}, {:object, object} | rest], pending: item} = state),
    do: close(state, rest, 2, Object.put(object, key, item))

  defp close_object(state), do: fail_at("Objects must consist of key:value pairs", state)

  defp push(state, frame), do: %{state | stack: [frame | state.stack], depth: state.depth + 1}

  defp close(state, rest, count, value) do
    updated = %{state | stack: rest, depth: state.depth - count, pending: :unset}
    put_value(updated, value, state, false)
  end

  defp put_value(%{depth: 0, many: many} = state, value, _position, _eof?) when is_list(many),
    do: %{state | many: [value | many]}

  defp put_value(%{pending: :unset, depth: 0, result: :unset} = state, value, _position, _eof?),
    do: %{state | result: value}

  defp put_value(%{depth: 0}, _value, _position, _eof?), do: fail("Unexpected extra JSON values")

  defp put_value(%{pending: :unset} = state, value, _position, _eof?),
    do: %{state | pending: value}

  defp put_value(_state, _value, position, eof?),
    do: fail_at("Expected separator between values", position, eof?)

  defp read_string(quoted, state) do
    case Elixir.JSON.decode(quoted) do
      {:ok, string} -> string
      {:error, _} -> read_escapes(binary_part(quoted, 1, byte_size(quoted) - 2), state, [])
    end
  end

  defp read_escapes("", _state, output), do: output |> Enum.reverse() |> IO.iodata_to_binary()

  defp read_escapes(<<"\\u", rest::binary>>, state, output) do
    {codepoint, rest} = read_hex(rest, state)
    {codepoint, rest} = read_surrogate(codepoint, rest, state)
    read_escapes(rest, state, [<<codepoint::utf8>> | output])
  end

  defp read_escapes(<<?\\, char, rest::binary>>, state, output) when is_map_key(@escapes, char),
    do: read_escapes(rest, state, [Map.fetch!(@escapes, char) | output])

  defp read_escapes(<<?\\, _rest::binary>>, state, _output), do: fail_at("Invalid escape", state)

  defp read_escapes(<<byte, _rest::binary>>, state, _output) when byte < 32 do
    fail_at(
      "Invalid string: control characters from U+0000 through U+001F must be escaped",
      state
    )
  end

  defp read_escapes(<<byte, rest::binary>>, state, output),
    do: read_escapes(rest, state, [byte | output])

  defp read_hex(<<hex::binary-size(4), rest::binary>>, state) do
    case hex_value(hex) do
      {:ok, codepoint} -> {codepoint, rest}
      :error -> fail_at(~S'Invalid characters in \uXXXX escape', state)
    end
  end

  defp read_hex(_rest, state), do: fail_at(~S'Invalid \uXXXX escape', state)

  defverified hex_value(<<a, b, c, d>>) do
    a = hex_digit(a)
    b = hex_digit(b)
    c = hex_digit(c)
    d = hex_digit(d)

    if a < 0 or b < 0 or c < 0 or d < 0,
      do: :error,
      else: {:ok, ((a * 16 + b) * 16 + c) * 16 + d}
  end

  defverified hex_value(_hex), do: :error

  defp hex_digit(byte) when byte in ?0..?9, do: byte - ?0
  defp hex_digit(byte) when byte in ?A..?F, do: byte - ?A + 10
  defp hex_digit(byte) when byte in ?a..?f, do: byte - ?a + 10
  defp hex_digit(_byte), do: -1

  defverified read_surrogate(high, rest, state) when high in 0xD800..0xDBFF do
    with <<"\\u", hex::binary-size(4), suffix::binary>> <- rest,
         {:ok, low} when low in 0xDC00..0xDFFF <- hex_value(hex) do
      {0x10000 + (high - 0xD800) * 1024 + low - 0xDC00, suffix}
    else
      _ -> fail_at(~S'Invalid \uXXXX\uXXXX surrogate pair escape', state)
    end
  end

  defverified read_surrogate(low, rest, _state) when low in 0xDC00..0xDFFF, do: {0xFFFD, rest}
  defverified read_surrogate(codepoint, rest, _state), do: {codepoint, rest}

  defp advance(state, ?\n), do: %{state | line: state.line + 1, column: 0}
  defp advance(state, _char), do: %{state | column: state.column + 1}

  defp advance_string(state, string) do
    case :binary.matches(string, "\n") do
      [] ->
        %{state | column: state.column + byte_size(string)}

      matches ->
        {offset, 1} = List.last(matches)
        %{state | line: state.line + length(matches), column: byte_size(string) - offset - 1}
    end
  end

  defp before_null(string), do: string |> :binary.split(<<0>>) |> hd()

  @spec fail_at(String.t(), %__MODULE__{}) :: no_return()
  @spec fail_at(String.t(), %__MODULE__{}, boolean()) :: no_return()
  defp fail_at(message, state, eof? \\ false) do
    suffix = if eof?, do: " at EOF", else: ""
    fail("#{message}#{suffix} at line #{state.line}, column #{state.column}")
  end

  defp fail(message), do: throw({:json_error, message})
end
