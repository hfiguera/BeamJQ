defmodule BeamJQ.Value do
  @moduledoc false

  import Kernel, except: [length: 1]
  import BeamJQ.Number, only: [is_numeric: 1]
  alias BeamJQ.{Decimal, JSON, Number, Object, RuntimeError}

  @array_index_limit 2_147_483_648
  @replacement_codepoint 0xFFFD

  def type(nil), do: "null"
  def type(value) when is_boolean(value), do: "boolean"
  def type(value) when is_numeric(value), do: "number"
  def type(value) when is_binary(value), do: "string"
  def type(value) when is_list(value), do: "array"
  def type({:array, _items}), do: "array"
  def type(value) when is_map(value), do: "object"

  def length(nil), do: {:ok, {:number, 0}}
  def length({:array, items}), do: length(items)
  def length(items) when is_list(items), do: array_length(items)
  def length(value) when is_binary(value), do: {:ok, {:number, codepoints(value, 0)}}
  def length(value) when is_map(value), do: {:ok, {:number, map_size(Object.fields(value))}}
  def length(value) when is_numeric(value), do: {:ok, Number.absolute(value)}
  def length(value), do: {:error, RuntimeError.invalid_length(value)}

  def array_length(items), do: {:ok, {:number, Kernel.length(items)}}

  def reverse_array({:array, items}), do: {:ok, {:array, :lists.reverse(items, [])}}
  def reverse_array(_value), do: :fallback

  def keys({:array, items}), do: keys(items)

  def keys(items) when is_list(items) do
    {:ok, {:array, array_keys(items, 0, [])}}
  end

  def keys(object) when is_map(object) do
    # UTF-8 byte order preserves Unicode codepoint order.
    {:ok, {:array, object |> Object.fields() |> Map.keys() |> Enum.sort()}}
  end

  def keys(value), do: {:error, RuntimeError.invalid_keys(value)}

  def keys_unsorted(value) when is_map(value),
    do: {:ok, {:array, Enum.map(Object.entries(value), &elem(&1, 0))}}

  def keys_unsorted(value), do: keys(value)

  defp array_keys([], _index, reversed), do: :lists.reverse(reversed, [])

  defp array_keys([_item | rest], index, reversed),
    do: array_keys(rest, index + 1, [{:number, index} | reversed])

  def utf8bytelength(value) when is_binary(value), do: {:ok, {:number, byte_size(value)}}

  def utf8bytelength(value),
    do: {:error, RuntimeError.invalid_type(value, "only strings have UTF-8 byte length")}

  def utf8_size(string), do: codepoints(string, 0)

  def utf8_slice(string, start, stop) do
    selected = drop_codepoints(string, start)
    suffix = drop_codepoints(selected, stop - start)
    binary_part(selected, 0, byte_size(selected) - byte_size(suffix))
  end

  def toboolean("true"), do: {:ok, true}
  def toboolean("false"), do: {:ok, false}

  def toboolean(value),
    do: {:error, RuntimeError.invalid_type(value, "cannot be parsed as a boolean")}

  def has(nil, _key), do: {:ok, false}
  def has({:array, items}, key), do: has(items, key)

  def has(object, key) when is_map(object) and is_binary(key) do
    {:ok, Map.has_key?(Object.fields(object), key)}
  end

  def has(items, key) when is_list(items) and is_numeric(key) do
    case Number.double(key) do
      index when is_number(index) and index > -1 and index < @array_index_limit ->
        {:ok, has_index?(items, trunc(index))}

      _outside_bounds ->
        {:ok, false}
    end
  end

  def has(value, key), do: {:error, RuntimeError.invalid_has(value, key)}

  defp has_index?([], _index), do: false
  defp has_index?([_value | _rest], 0), do: true
  defp has_index?([_value | rest], index), do: has_index?(rest, index - 1)

  def string_predicate(:startswith, string, prefix) when is_binary(string) and is_binary(prefix),
    do: {:ok, String.starts_with?(string, prefix)}

  def string_predicate(:endswith, string, suffix) when is_binary(string) and is_binary(suffix),
    do: {:ok, String.ends_with?(string, suffix)}

  def string_predicate(name, _string, _pattern),
    do: {:error, RuntimeError.from_value("#{name}() requires string inputs")}

  def trim(:both, string) when is_binary(string),
    do: {:ok, trim_right(trim_left(string))}

  def trim(:left, string) when is_binary(string), do: {:ok, trim_left(string)}
  def trim(:right, string) when is_binary(string), do: {:ok, trim_right(string)}

  def trim(_direction, _value),
    do: {:error, RuntimeError.from_value("trim input must be a string")}

  defp trim_left(<<codepoint::utf8, rest::binary>> = string) do
    if whitespace?(codepoint), do: trim_left(rest), else: string
  end

  defp trim_left(string), do: string

  defp trim_right(string) do
    suffix = trailing_whitespace(string, string)
    binary_part(string, 0, byte_size(string) - byte_size(suffix))
  end

  defp trailing_whitespace(<<codepoint::utf8, rest::binary>>, suffix) do
    suffix = if whitespace?(codepoint), do: suffix, else: rest
    trailing_whitespace(rest, suffix)
  end

  defp trailing_whitespace(<<_byte, rest::binary>>, _suffix),
    do: trailing_whitespace(rest, rest)

  defp trailing_whitespace(<<>>, suffix), do: suffix

  defp whitespace?(codepoint) do
    codepoint in 0x09..0x0D or codepoint in 0x2000..0x200A or
      codepoint in [0x20, 0x85, 0xA0, 0x1680, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000]
  end

  def explode(string) when is_binary(string) do
    codepoints = for <<codepoint::utf8 <- string>>, do: {:number, codepoint}
    {:ok, {:array, codepoints}}
  end

  def explode(_value),
    do: {:error, RuntimeError.from_value("explode input must be a string")}

  def implode({:array, items}), do: implode(items)

  def implode(items) when is_list(items) do
    case implode_chunks(items) do
      {:ok, chunks} -> {:ok, IO.iodata_to_binary(chunks)}
      {:invalid, value} -> {:error, RuntimeError.invalid_codepoint(value)}
    end
  end

  def implode(_value), do: {:error, RuntimeError.from_value("implode input must be an array")}

  def implode_chunks(items), do: implode_chunks(items, [])

  defp implode_chunks([], characters), do: {:ok, :lists.reverse(characters, [])}

  defp implode_chunks([value | rest], characters) do
    case codepoint(value) do
      :invalid -> {:invalid, value}
      codepoint -> implode_chunks(rest, [<<codepoint::utf8>> | characters])
    end
  end

  defp codepoint({:number, value}) when value in 0..0x10FFFF and value not in 0xD800..0xDFFF,
    do: value

  defp codepoint(value) when is_numeric(value), do: normalize_codepoint(Number.double(value))
  defp codepoint(_value), do: :invalid

  defp normalize_codepoint(:nan), do: :invalid

  defp normalize_codepoint(number) when is_number(number) and number > -1 and number < 0x110000 do
    codepoint = trunc(number)
    if codepoint in 0xD800..0xDFFF, do: @replacement_codepoint, else: codepoint
  end

  defp normalize_codepoint(_number), do: @replacement_codepoint

  def split("", separator) when is_binary(separator), do: {:ok, {:array, []}}
  def split(string, "") when is_binary(string), do: {:ok, {:array, String.codepoints(string)}}

  def split(string, separator) when is_binary(string) and is_binary(separator),
    do: {:ok, {:array, :binary.split(string, separator, [:global])}}

  def split(_value, _separator),
    do: {:error, RuntimeError.from_value("split input and separator must be strings")}

  def strindices(string, pattern) when is_binary(string) and is_binary(pattern),
    do: {:ok, string_indices(string, pattern)}

  def strindices(string, _pattern) when not is_binary(string),
    do: {:error, RuntimeError.invalid_type(string, "cannot be searched, as it is not a string")}

  def strindices(_string, pattern),
    do: {:error, RuntimeError.invalid_type(pattern, "is not a string")}

  def join_value(nil), do: ""
  def join_value(value) when is_numeric(value) or is_boolean(value), do: JSON.encode(value)
  def join_value(value), do: value

  def tonumber(value) when is_binary(value) do
    case Decimal.parse(value) do
      {:ok, number} -> {:ok, number}
      :error -> tonumber_error(value)
    end
  end

  def tonumber(value), do: tonumber_error(value)

  defp tonumber_error(value),
    do: {:error, RuntimeError.invalid_type(value, "cannot be parsed as a number")}

  def string_indices(_string, ""), do: {:array, []}

  def string_indices(string, pattern) do
    {:array, string_indices(string, :binary.compile_pattern(pattern), 0, [])}
  end

  defp string_indices(string, pattern, index, matches) do
    case :binary.match(string, pattern) do
      {offset, _length} ->
        # Step past the first codepoint of the match so overlaps remain visible.
        <<prefix::binary-size(^offset), _::utf8, rest::binary>> = string
        position = codepoints(prefix, index)
        string_indices(rest, pattern, position + 1, [position | matches])

      :nomatch ->
        Enum.reverse(matches)
    end
  end

  defp codepoints(<<>>, count), do: count
  defp codepoints(<<_::utf8, rest::binary>>, count), do: codepoints(rest, count + 1)

  defp drop_codepoints(string, 0), do: string
  defp drop_codepoints(<<_::utf8, rest::binary>>, count), do: drop_codepoints(rest, count - 1)
end
