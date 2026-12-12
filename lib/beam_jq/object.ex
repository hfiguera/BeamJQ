defmodule BeamJQ.Object do
  @moduledoc false

  @legacy_map_order String.to_integer(System.otp_release()) < 29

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

  # On OTP 27 and 28 the bulk map functions can return large maps in
  # reverse iterator order. Match .[] and the JSON encoder on those runtimes.
  if @legacy_map_order do
    def from_map(map) when map_size(map) > 32 do
      reverse_keys = Enum.reduce(map, [], fn {key, _}, acc -> [key | acc] end)
      %__MODULE__{fields: map, reverse_keys: reverse_keys}
    end
  end

  def from_map(map) do
    %__MODULE__{
      fields: map,
      reverse_keys: :lists.reverse(Map.keys(map), [])
    }
  end

  def entries(%__MODULE__{fields: fields} = object) do
    Enum.map(keys(object), &{&1, Map.fetch!(fields, &1)})
  end

  if @legacy_map_order do
    def entries(map) when map_size(map) > 32, do: :maps.to_list(:maps.iterator(map))
  end

  def entries(map), do: Map.to_list(map)
end
