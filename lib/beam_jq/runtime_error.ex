defmodule BeamJQ.RuntimeError do
  @moduledoc "An error produced while evaluating a compiled filter."

  alias BeamJQ.{Decimal, Number, Object, Value}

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
    index_error(value, Value.type(key), display(key))
  end

  @doc false
  def invalid_iteration(value) do
    display = value |> encode() |> truncate()
    %__MODULE__{message: "Cannot iterate over #{Value.type(value)} (#{display})"}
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
    %__MODULE__{
      message: "Cannot update field at #{Value.type(key)} index of #{Value.type(value)}"
    }
  end

  @doc false
  def invalid_path_delete(value, key) do
    message =
      case Value.type(value) do
        "array" -> "Cannot delete #{Value.type(key)} element of array"
        "object" -> "Cannot delete #{Value.type(key)} field of object"
        type -> "Cannot delete fields from #{type}"
      end

    %__MODULE__{message: message}
  end

  @doc false
  def invalid_deletion_path(value) do
    %__MODULE__{message: "Path must be specified as array, not #{Value.type(value)}"}
  end

  @doc false
  def invalid_object_key(key) do
    display = key |> encode() |> truncate()
    %__MODULE__{message: "Cannot use #{Value.type(key)} (#{display}) as object key"}
  end

  @doc false
  def invalid_negation(value), do: %__MODULE__{message: "#{describe(value)} cannot be negated"}

  @doc false
  def invalid_length(value), do: %__MODULE__{message: "#{describe(value)} has no length"}

  @doc false
  def invalid_keys(value), do: %__MODULE__{message: "#{describe(value)} has no keys"}

  @doc false
  def invalid_has(value, key) do
    %__MODULE__{message: "Cannot check whether #{Value.type(value)} has a #{Value.type(key)} key"}
  end

  @doc false
  def invalid_order(value) do
    %__MODULE__{message: "#{describe(value)} cannot be sorted, as it is not an array"}
  end

  @doc false
  def invalid_order(value, keys) do
    %__MODULE__{
      message:
        "#{describe(value)} and #{describe(keys)} cannot be sorted, as they are not both arrays"
    }
  end

  @doc false
  def invalid_extremum(value, keys) do
    %__MODULE__{message: "#{describe(value)} and #{describe(keys)} cannot be iterated over"}
  end

  @doc false
  def comparison_too_deep, do: %__MODULE__{message: "Comparison too deep"}

  @doc false
  def equality_too_deep, do: %__MODULE__{message: "Equality check too deep"}

  @doc false
  def invalid_arithmetic(left, right, description), do: invalid_operands(left, right, description)

  @doc false
  def invalid_type(value, description),
    do: %__MODULE__{message: "#{describe(value)} #{description}"}

  @doc false
  def invalid_containment(left, right),
    do: invalid_operands(left, right, "cannot have their containment checked")

  @doc false
  def invalid_codepoint(value) do
    %__MODULE__{
      message: "#{describe(value)} can't be imploded, unicode codepoint needs to be numeric"
    }
  end

  defp invalid_operands(left, right, description) do
    %__MODULE__{message: "#{describe(left)} and #{describe(right)} #{description}"}
  end

  defp describe(value), do: "#{Value.type(value)} (#{display(value)})"

  defp index_error(value, key_kind, display) do
    %__MODULE__{message: "Cannot index #{Value.type(value)} with #{key_kind} (#{display})"}
  end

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
