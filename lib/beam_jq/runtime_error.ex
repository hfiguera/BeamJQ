defmodule BeamJQ.RuntimeError do
  @moduledoc "An error produced while evaluating a compiled filter."

  import BeamJQ.Number, only: [is_numeric: 1]
  alias BeamJQ.{Decimal, Number, Object}

  defexception [:message, payload: :message]

  @type t :: %__MODULE__{message: String.t(), payload: :message | {:value, term()}}

  @doc false
  def from_value(value) when is_binary(value),
    do: %__MODULE__{message: value, payload: {:value, value}}

  def from_value(value), do: %__MODULE__{message: encode(value), payload: {:value, value}}

  @doc false
  def catch_value(%__MODULE__{payload: {:value, value}}), do: value
  def catch_value(%__MODULE__{message: message}), do: message

  @doc false
  def invalid_index(value, key) do
    index_error(value, kind(key), key |> encode() |> truncate())
  end

  @doc false
  def invalid_iteration(value) do
    display = value |> encode() |> truncate()
    %__MODULE__{message: "Cannot iterate over #{kind(value)} (#{display})"}
  end

  @doc false
  def invalid_path(value, :result) do
    %__MODULE__{message: "Invalid path expression with result #{display(value)}"}
  end

  def invalid_path(value, :iterate) do
    %__MODULE__{
      message: "Invalid path expression near attempt to iterate through #{display(value)}"
    }
  end

  def invalid_path(value, {:index, key}) do
    message =
      "Invalid path expression near attempt to access element #{display(key)} of #{display(value)}"

    %__MODULE__{message: message}
  end

  @doc false
  def invalid_path_update(value, key) do
    %__MODULE__{message: "Cannot update field at #{kind(key)} index of #{kind(value)}"}
  end

  @doc false
  def invalid_path_delete(value, key) do
    message =
      case kind(value) do
        "array" -> "Cannot delete #{kind(key)} element of array"
        "object" -> "Cannot delete #{kind(key)} field of object"
        type -> "Cannot delete fields from #{type}"
      end

    %__MODULE__{message: message}
  end

  @doc false
  def invalid_object_key(key) do
    display = key |> encode() |> truncate()
    %__MODULE__{message: "Cannot use #{kind(key)} (#{display}) as object key"}
  end

  @doc false
  def invalid_negation(value), do: %__MODULE__{message: "#{describe(value)} cannot be negated"}

  @doc false
  def invalid_arithmetic(left, right, description) do
    %__MODULE__{message: "#{describe(left)} and #{describe(right)} #{description}"}
  end

  defp describe(value), do: "#{kind(value)} (#{value |> encode() |> truncate()})"

  defp index_error(value, key_kind, display) do
    %__MODULE__{message: "Cannot index #{kind(value)} with #{key_kind} (#{display})"}
  end

  defp kind(nil), do: "null"
  defp kind(value) when is_map(value), do: "object"
  defp kind(value) when is_list(value), do: "array"
  defp kind({:array, _items}), do: "array"
  defp kind({:slice, _, _}), do: "object"
  defp kind(value) when is_binary(value), do: "string"
  defp kind(value) when is_numeric(value), do: "number"
  defp kind(value) when is_boolean(value), do: "boolean"

  defp truncate(encoded) when byte_size(encoded) <= 29, do: encoded
  defp truncate(<<"\"", _::binary>> = encoded), do: utf8_prefix(encoded, 25) <> "...\""
  defp truncate(<<"{", _::binary>> = encoded), do: utf8_prefix(encoded, 25) <> "...}"
  defp truncate(<<"[", _::binary>> = encoded), do: utf8_prefix(encoded, 25) <> "...]"
  defp truncate(encoded), do: binary_part(encoded, 0, 26) <> "..."

  defp encode(%Object{fields: fields} = object) do
    pairs = Enum.map_join(Object.keys(object), ",", &encode_pair(&1, Map.fetch!(fields, &1)))
    "{" <> pairs <> "}"
  end

  defp encode(map) when is_map(map) do
    "{" <> Enum.map_join(map, ",", fn {key, value} -> encode_pair(key, value) end) <> "}"
  end

  defp encode(array) when is_list(array), do: "[" <> Enum.map_join(array, ",", &encode/1) <> "]"
  defp encode({:array, items}), do: encode(items)
  defp encode({:slice, first, last}), do: "{\"start\":#{encode(first)},\"end\":#{encode(last)}}"
  defp encode({:number, value}), do: Number.display(value)
  defp encode({:decimal, _, _, _, _} = value), do: Decimal.display(value)
  defp encode(value) when is_float(value), do: value |> Decimal.from_float() |> Decimal.display()

  defp encode(value) when is_binary(value) do
    value
    |> JSON.encode!()
    |> String.replace(<<127>>, "\\u007f")
    |> String.replace(~r/\\\\|\\u[0-9A-F]{4}/, &String.downcase/1)
  end

  defp encode(value), do: JSON.encode!(value)

  defp encode_pair(key, value), do: encode(key) <> ":" <> encode(value)

  defp display(value), do: value |> encode() |> truncate()

  defp utf8_prefix(encoded, bytes) do
    case :unicode.characters_to_binary(binary_part(encoded, 0, bytes)) do
      prefix when is_binary(prefix) -> prefix
      {:incomplete, prefix, _rest} -> prefix
    end
  end
end
