defmodule BeamJQ.Program do
  @moduledoc "An immutable filter compiled by BeamJQ.compile/1."

  alias BeamJQ.Object

  @enforce_keys [:filter]
  defstruct [:filter]

  @type literal :: number() | String.t() | boolean() | nil | {:array, [literal()]} | Object.t()

  @type filter ::
          :identity
          | :empty
          | :inputs
          | :iterate
          | {:literal, literal()}
          | {:array, filter()}
          | {:object, [{filter(), filter()}]}
          | {:access, String.t() | integer()}
          | {:slice, integer() | nil, integer() | nil}
          | {:optional, filter()}
          | {:comma, [filter()]}
          | {:pipe, filter(), filter()}
  @opaque t :: %__MODULE__{filter: filter()}
end
