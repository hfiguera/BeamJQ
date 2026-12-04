defmodule BeamJQ.JSON do
  @moduledoc false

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

  defp encode(_value, depth) when depth > @max_depth, do: "<skipped: too deep>"
  defp encode({:array, items}, depth), do: encode(items, depth)

  defp encode(items, depth) when is_list(items) do
    ["[", Enum.map_intersperse(items, ",", &encode(&1, depth + 1)), "]"]
  end

  defp encode(object, depth) when is_map(object) do
    fields =
      object
      |> Object.entries()
      |> Enum.map_intersperse(",", fn {key, value} ->
        [encode_string(key), ":", encode(value, depth + 1)]
      end)

    ["{", fields, "}"]
  end

  defp encode({:number, value}, _depth), do: Number.display(value)
  defp encode({:decimal, _, _, _, _} = value, _depth), do: Decimal.display(value)

  defp encode(value, _depth) when is_float(value),
    do: value |> Decimal.from_float() |> Decimal.display()

  defp encode(value, _depth) when is_binary(value), do: encode_string(value)
  defp encode(value, _depth), do: Elixir.JSON.encode!(value)

  defp encode_string(value) do
    value
    |> Elixir.JSON.encode!()
    |> String.replace(<<127>>, "\\u007f")
    |> String.replace(~r/\\\\|\\u[0-9A-F]{4}/, &String.downcase/1)
  end
end
