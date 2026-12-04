defmodule BeamJQ.Object do
  @moduledoc false

  defstruct fields: %{}, reverse_keys: []

  @type t :: %__MODULE__{fields: %{optional(String.t()) => term()}, reverse_keys: [String.t()]}

  def put(%__MODULE__{fields: fields, reverse_keys: keys} = object, key, value) do
    keys = if Map.has_key?(fields, key), do: keys, else: [key | keys]
    %{object | fields: Map.put(fields, key, value), reverse_keys: keys}
  end

  def drop(%__MODULE__{fields: fields, reverse_keys: keys}, keys_to_drop) do
    removed = MapSet.new(keys_to_drop)

    %__MODULE__{
      fields: Map.drop(fields, keys_to_drop),
      reverse_keys: Enum.reject(keys, &MapSet.member?(removed, &1))
    }
  end

  def keys(%__MODULE__{reverse_keys: keys}), do: :lists.reverse(keys, [])

  def fields(%__MODULE__{fields: fields}), do: fields
  def fields(map), do: map

  def from_map(%__MODULE__{} = object), do: object
  def from_map(empty) when empty == %{}, do: %__MODULE__{}

  def from_map(map) do
    %__MODULE__{
      fields: map,
      reverse_keys: Enum.reduce(map, [], fn {key, _}, keys -> [key | keys] end)
    }
  end

  def entries(%__MODULE__{fields: fields} = object) do
    Enum.map(keys(object), &{&1, Map.fetch!(fields, &1)})
  end

  def entries(map), do: Map.to_list(map)
end
