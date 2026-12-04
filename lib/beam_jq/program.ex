defmodule BeamJQ.Program do
  @moduledoc "An immutable filter compiled by BeamJQ.compile/1."

  alias BeamJQ.{Decimal, Object}

  @enforce_keys [:filter]
  defstruct [:filter]

  @type literal ::
          integer()
          | Decimal.t()
          | String.t()
          | boolean()
          | nil
          | {:array, [literal()]}
          | Object.t()
  @type operator ::
          :add
          | :subtract
          | :multiply
          | :divide
          | :remainder
          | :eq
          | :neq
          | :lt
          | :lte
          | :gt
          | :gte

  @type filter ::
          :identity
          | :empty
          | :inputs
          | :iterate
          | :not
          | :truthy
          | {:literal, literal()}
          | {:array, filter()}
          | {:object, [{filter(), filter()}]}
          | {:negate, filter()}
          | {:binary, operator(), filter(), filter()}
          | {:conditional, filter(), filter(), filter()}
          | {:alternative, filter(), filter()}
          | {:assignment, :assign | :update, filter(), filter()}
          | {:try, filter(), filter()}
          | {:raise, filter()}
          | {:variable, reference()}
          | {:bind, reference(), filter(), filter()}
          | {:fold, filter(), reference(), filter(), filter(), :reduce | {:foreach, filter()}}
          | {:define, reference(), [reference()], filter(), filter()}
          | {:call, reference(), [filter()]}
          | {:index, filter(), filter(), boolean()}
          | {:access, String.t() | integer()}
          | {:slice, integer() | nil, integer() | nil}
          | {:optional, filter()}
          | {:optional_access, filter()}
          | {:comma, [filter()]}
          | {:pipe, filter(), filter()}
  @opaque t :: %__MODULE__{filter: filter()}
end
