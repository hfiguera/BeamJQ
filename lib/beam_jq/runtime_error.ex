defmodule BeamJQ.RuntimeError do
  @moduledoc "An error produced while evaluating a compiled filter."

  defexception [:message]

  @type t :: %__MODULE__{message: String.t()}

  @doc false
  def invalid_index(value, key) do
    %__MODULE__{message: "Cannot index #{kind(value)} with #{kind(key)} (#{display_key(key)})"}
  end

  defp kind(value) when is_map(value), do: "object"
  defp kind(value) when is_list(value), do: "array"
  defp kind(value) when is_binary(value), do: "string"
  defp kind(value) when is_number(value), do: "number"
  defp kind(value) when is_boolean(value), do: "boolean"

  defp display_key(key) do
    encoded = encode_key(key)

    cond do
      byte_size(encoded) <= 29 -> encoded
      is_binary(key) -> utf8_prefix(encoded, 25) <> "...\""
      true -> binary_part(encoded, 0, 26) <> "..."
    end
  end

  defp encode_key(key) when is_binary(key) do
    key
    |> JSON.encode!()
    |> String.replace(<<127>>, "\\u007f")
    |> String.replace(~r/\\\\|\\u[0-9A-F]{4}/, &String.downcase/1)
  end

  defp encode_key(key), do: Integer.to_string(key)

  defp utf8_prefix(encoded, bytes) do
    case :unicode.characters_to_binary(binary_part(encoded, 0, bytes)) do
      prefix when is_binary(prefix) -> prefix
      {:incomplete, prefix, _rest} -> prefix
    end
  end
end
