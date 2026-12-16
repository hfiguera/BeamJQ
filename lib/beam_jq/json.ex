defmodule BeamJQ.JSON do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  alias BeamJQ.{Decimal, JSON.Parser, Number, Object, RuntimeError}

  @max_depth 10_000

  def encode(value), do: value |> encode(0) |> IO.iodata_to_binary()

  def decode(source) when is_binary(source) do
    case Parser.decode(source) do
      {:ok, value} -> {:ok, value}
      {:error, message} -> {:error, %RuntimeError{message: message}}
    end
  end

  def decode(value), do: {:error, RuntimeError.invalid_type(value, "only strings can be parsed")}

  defverified encode(_value, depth) when depth > @max_depth, do: "<skipped: too deep>"
  defverified encode({:array, items}, depth), do: encode(items, depth)

  defverified encode(items, depth) when is_list(items), do: [?[ | encode_items(items, depth + 1)]

  defverified encode(object, depth) when is_map(object),
    do: [?{ | encode_fields(Object.entries(object), depth + 1)]

  defverified encode({:number, value}, _depth), do: Number.display(value)
  defverified encode({:decimal, _, _, _, _} = value, _depth), do: Decimal.display(value)

  defverified encode(value, _depth) when is_float(value),
    do: value |> Decimal.from_float() |> Decimal.display()

  defverified encode(value, _depth) when is_binary(value), do: encode_string(value)
  defverified encode(value, _depth), do: Elixir.JSON.encode!(value)

  defp encode_items([], _depth), do: [?]]
  defp encode_items([item], depth), do: [encode(item, depth), ?]]

  defp encode_items([item | rest], depth),
    do: [encode(item, depth), ?, | encode_items(rest, depth)]

  defp encode_fields([], _depth), do: [?}]

  defp encode_fields([{key, value} | rest], depth) do
    name = encode_string(key)
    encoded = encode(value, depth)
    tail = if rest == [], do: [?}], else: [?, | encode_fields(rest, depth)]
    [name, ?:, encoded | tail]
  end

  # Keep unescaped spans as binaries. Only JSON controls, DEL, backslash
  # and quote need escaping. A literal backslash never starts a Unicode escape.
  @escapes Map.new([?", ?\\, 127 | Enum.to_list(0..31)], fn byte ->
             encoded = Elixir.JSON.encode!(<<byte>>)
             escape = binary_part(encoded, 1, byte_size(encoded) - 2)
             {byte, if(byte == 127, do: "\\u007f", else: String.downcase(escape))}
           end)

  # OTP can encode long strings in bulk when no escape needs jq spelling.
  defp encode_string(value) when byte_size(value) > 512 do
    encoded = Elixir.JSON.encode!(value)

    if :binary.match(encoded, <<127>>) != :nomatch or
         (byte_size(encoded) > byte_size(value) + 2 and :binary.match(encoded, "\\u") != :nomatch),
       do: escape(value, value, ?"),
       else: encoded
  end

  defp encode_string(value), do: escape(value, value, ?")

  defp escape(<<byte, rest::binary>>, span, acc) when byte in 32..126 and byte not in [?", ?\\],
    do: escape(rest, span, acc)

  defp escape(<<byte, rest::binary>> = tail, span, acc) when is_map_key(@escapes, byte) do
    prefix = binary_part(span, 0, byte_size(span) - byte_size(tail))
    escape(rest, rest, [acc, prefix, Map.fetch!(@escapes, byte)])
  end

  defp escape(<<_::utf8, rest::binary>>, span, acc), do: escape(rest, span, acc)
  defp escape("", span, acc), do: [acc, span, ?"]
  defp escape(invalid, _, _), do: Elixir.JSON.encode!(invalid)
end
