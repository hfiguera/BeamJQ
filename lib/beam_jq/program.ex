defmodule BeamJQ.Program do
  @moduledoc "An immutable filter compiled by BeamJQ.compile/1."

  @enforce_keys [:filters]
  defstruct [:filters, :after_inputs]

  @type filter :: :identity | :empty | {:literal, integer() | nil | []}
  @opaque t :: %__MODULE__{filters: [filter()], after_inputs: [filter()] | nil}
end
