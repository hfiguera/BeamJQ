defmodule BeamJQ.Program do
  @moduledoc "An immutable filter compiled by BeamJQ.compile/1."

  @enforce_keys [:filter]
  defstruct [:filter]

  @type filter ::
          :identity
          | :empty
          | :inputs
          | {:literal, integer() | nil | []}
          | {:access, String.t() | integer()}
          | {:comma, [filter()]}
          | {:pipe, filter(), filter()}
  @opaque t :: %__MODULE__{filter: filter()}
end
