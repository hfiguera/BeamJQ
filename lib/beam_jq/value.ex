defmodule BeamJQ.Value do
  @moduledoc false

  import Kernel, except: [length: 1]
  import BeamJQ.Number, only: [is_numeric: 1]
  alias BeamJQ.{Number, Object, RuntimeError}

  @array_index_limit 2_147_483_648

  def type(nil), do: "null"
  def type(value) when is_boolean(value), do: "boolean"
  def type(value) when is_numeric(value), do: "number"
  def type(value) when is_binary(value), do: "string"
  def type(value) when is_list(value), do: "array"
  def type({:array, _items}), do: "array"
  def type(value) when is_map(value), do: "object"

  def length(nil), do: {:ok, {:number, 0}}
  def length({:array, items}), do: length(items)
  def length(items) when is_list(items), do: {:ok, {:number, Kernel.length(items)}}
  def length(value) when is_binary(value), do: {:ok, {:number, codepoints(value, 0)}}
  def length(value) when is_map(value), do: {:ok, {:number, map_size(Object.fields(value))}}
  def length(value) when is_numeric(value), do: {:ok, Number.absolute(value)}
  def length(value), do: {:error, RuntimeError.invalid_length(value)}

  def keys({:array, items}), do: keys(items)

  def keys(items) when is_list(items) do
    indices = Enum.map(0..(Kernel.length(items) - 1)//1, &{:number, &1})
    {:ok, {:array, indices}}
  end

  def keys(object) when is_map(object) do
    # UTF-8 byte order preserves Unicode codepoint order.
    {:ok, {:array, object |> Object.fields() |> Map.keys() |> Enum.sort()}}
  end

  def keys(value), do: {:error, RuntimeError.invalid_keys(value)}

  def has(nil, _key), do: {:ok, false}
  def has({:array, items}, key), do: has(items, key)

  def has(object, key) when is_map(object) and is_binary(key) do
    {:ok, Map.has_key?(Object.fields(object), key)}
  end

  def has(items, key) when is_list(items) and is_numeric(key) do
    case Number.double(key) do
      index when is_number(index) and index > -1 and index < @array_index_limit ->
        {:ok, match?({:ok, _}, Enum.fetch(items, trunc(index)))}

      _outside_bounds ->
        {:ok, false}
    end
  end

  def has(value, key), do: {:error, RuntimeError.invalid_has(value, key)}

  defp codepoints(<<>>, count), do: count
  defp codepoints(<<_::utf8, rest::binary>>, count), do: codepoints(rest, count + 1)
end
