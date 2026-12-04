defmodule BeamJQ.Object do
  @moduledoc false

  defstruct fields: %{}, reverse_keys: []

  @type t :: %__MODULE__{fields: %{optional(String.t()) => term()}, reverse_keys: [String.t()]}

  def put(%__MODULE__{fields: fields, reverse_keys: keys} = object, key, value) do
    keys = if Map.has_key?(fields, key), do: keys, else: [key | keys]
    %{object | fields: Map.put(fields, key, value), reverse_keys: keys}
  end

  def keys(%__MODULE__{reverse_keys: keys}), do: Enum.reverse(keys)
end
