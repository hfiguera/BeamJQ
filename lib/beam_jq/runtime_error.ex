defmodule BeamJQ.RuntimeError do
  @moduledoc "An error produced while evaluating a compiled filter."

  import BeamJQ.Internal, only: [defverified: 2]

  alias BeamJQ.{JSON, Value}

  defexception [:message, :exit_status, payload: :message]

  @type t :: %__MODULE__{
          message: String.t(),
          payload: :message | {:value, term()},
          exit_status: integer() | nil
        }

  @doc false
  def from_value(value) when is_binary(value),
    do: %__MODULE__{message: value, payload: {:value, value}}

  def from_value(value), do: %__MODULE__{message: JSON.encode(value), payload: {:value, value}}

  @doc false
  def catch_value(%__MODULE__{payload: {:value, value}}), do: value
  def catch_value(%__MODULE__{message: message}), do: message

  @doc false
  def invalid_index(value, key) do
    index_error(value, Value.type(key), display(key))
  end

  @doc false
  def invalid_iteration(value) do
    display = display(value)
    %__MODULE__{message: iteration_message(Value.type(value), display)}
  end

  @doc false
  def invalid_path(value, :result) do
    %__MODULE__{message: path_message(:result, display(value))}
  end

  def invalid_path(value, :iterate) do
    %__MODULE__{message: path_message(:iterate, display(value))}
  end

  def invalid_path(value, {:index, key}) do
    message =
      "Invalid path expression near attempt to access element #{display(key)} of #{display(value)}"

    %__MODULE__{message: message}
  end

  @doc false
  def invalid_path_update(value, key) do
    %__MODULE__{
      message:
        IO.iodata_to_binary([
          "Cannot update field at ",
          Value.type(key),
          " index of ",
          Value.type(value)
        ])
    }
  end

  @doc false
  def invalid_path_delete(value, key) do
    message =
      case Value.type(value) do
        "array" -> ["Cannot delete ", Value.type(key), " element of array"]
        "object" -> ["Cannot delete ", Value.type(key), " field of object"]
        type -> ["Cannot delete fields from ", type]
      end

    %__MODULE__{message: IO.iodata_to_binary(message)}
  end

  @doc false
  def invalid_deletion_path(value) do
    %__MODULE__{
      message: IO.iodata_to_binary(["Path must be specified as array, not ", Value.type(value)])
    }
  end

  @doc false
  def invalid_object_key(key) do
    display = display(key)
    %__MODULE__{message: "Cannot use #{Value.type(key)} (#{display}) as object key"}
  end

  @doc false
  def invalid_negation(value), do: %__MODULE__{message: "#{describe(value)} cannot be negated"}

  @doc false
  def invalid_length(false), do: %__MODULE__{message: "boolean (false) has no length"}
  def invalid_length(true), do: %__MODULE__{message: "boolean (true) has no length"}
  def invalid_length(value), do: %__MODULE__{message: describe(value) <> " has no length"}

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
    message =
      operands_message(
        Value.type(left),
        display(left),
        Value.type(right),
        display(right),
        description
      )

    %__MODULE__{message: message}
  end

  defverified iteration_message(type, rendered),
    do: IO.iodata_to_binary(["Cannot iterate over ", type, " (", rendered, ")"])

  defverified path_message(:result, rendered),
    do: IO.iodata_to_binary(["Invalid path expression with result ", rendered])

  defverified path_message(:iterate, rendered),
    do:
      IO.iodata_to_binary(["Invalid path expression near attempt to iterate through ", rendered])

  defverified operands_message(left_type, left, right_type, right, description) do
    IO.iodata_to_binary([
      left_type,
      " (",
      left,
      ") and ",
      right_type,
      " (",
      right,
      ") ",
      description
    ])
  end

  defp describe(value), do: "#{Value.type(value)} (#{display(value)})"

  defp index_error(value, key_kind, display) do
    %__MODULE__{message: "Cannot index #{Value.type(value)} with #{key_kind} (#{display})"}
  end

  defverified truncate(encoded) when byte_size(encoded) <= 29, do: encoded
  defverified truncate(<<"\"", _::binary>> = encoded), do: delimited_preview(encoded, "...\"")
  defverified truncate(<<"{", _::binary>> = encoded), do: delimited_preview(encoded, "...}")
  defverified truncate(<<"[", _::binary>> = encoded), do: delimited_preview(encoded, "...]")
  defverified truncate(encoded), do: binary_part(encoded, 0, 26) <> "..."

  defp delimited_preview(encoded, trailer), do: utf8_prefix(encoded, 25) <> trailer

  defp display(value), do: value |> JSON.encode() |> truncate()

  defverified utf8_prefix(encoded, budget) do
    suffix = utf8_suffix(encoded, budget)
    binary_part(encoded, 0, byte_size(encoded) - byte_size(suffix))
  end

  defp utf8_suffix(<<_::utf8, rest::binary>> = encoded, budget) do
    width = byte_size(encoded) - byte_size(rest)

    if width <= budget do
      utf8_suffix(rest, budget - width)
    else
      encoded
    end
  end

  defp utf8_suffix(encoded, _budget), do: encoded
end
