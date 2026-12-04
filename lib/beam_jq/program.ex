defmodule BeamJQ.Program do
  @moduledoc "An immutable filter compiled by BeamJQ.compile/1."

  @enforce_keys [:filter]
  defstruct [:filter]

  @type filter ::
          :identity
          | :empty
          | :inputs
          | :iterate
          | {:literal, integer() | nil | []}
          | {:access, String.t() | integer()}
          | {:slice, integer() | nil, integer() | nil}
          | {:optional, filter()}
          | {:comma, [filter()]}
          | {:pipe, filter(), filter()}
  @opaque t :: %__MODULE__{filter: filter()}
end
