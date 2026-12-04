defmodule BeamJQ.RuntimeError do
  @moduledoc "An error produced while evaluating a compiled filter."

  defexception [:message]

  @type t :: %__MODULE__{message: String.t()}

  @doc false
  def invalid_index(value, key) do
    index_error(value, kind(key), key |> encode() |> truncate())
  end

  @doc false
  def invalid_slice(value, first, last) do
    bounds = "{\"start\":#{encode(first)},\"end\":#{encode(last)}}"
    index_error(value, "object", truncate(bounds))
  end

  @doc false
  def invalid_iteration(value) do
    display = value |> encode() |> truncate()
    %__MODULE__{message: "Cannot iterate over #{kind(value)} (#{display})"}
  end

  defp index_error(value, key_kind, display) do
    %__MODULE__{message: "Cannot index #{kind(value)} with #{key_kind} (#{display})"}
  end

  defp kind(nil), do: "null"
  defp kind(value) when is_map(value), do: "object"
  defp kind(value) when is_list(value), do: "array"
  defp kind(value) when is_binary(value), do: "string"
  defp kind(value) when is_number(value), do: "number"
  defp kind(value) when is_boolean(value), do: "boolean"

  defp truncate(encoded) when byte_size(encoded) <= 29, do: encoded
  defp truncate(<<"\"", _::binary>> = encoded), do: utf8_prefix(encoded, 25) <> "...\""
  defp truncate(<<"{", _::binary>> = encoded), do: binary_part(encoded, 0, 25) <> "...}"
  defp truncate(encoded), do: binary_part(encoded, 0, 26) <> "..."

  defp encode(value) when is_binary(value) do
    value
    |> JSON.encode!()
    |> String.replace(<<127>>, "\\u007f")
    |> String.replace(~r/\\\\|\\u[0-9A-F]{4}/, &String.downcase/1)
  end

  defp encode(value), do: JSON.encode!(value)

  defp utf8_prefix(encoded, bytes) do
    case :unicode.characters_to_binary(binary_part(encoded, 0, bytes)) do
      prefix when is_binary(prefix) -> prefix
      {:incomplete, prefix, _rest} -> prefix
    end
  end
end
