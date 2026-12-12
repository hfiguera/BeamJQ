defmodule BeamJQ.Program do
  @moduledoc "A reusable jq filter compiled by `BeamJQ.compile/2`."

  alias BeamJQ.{Decimal, Object}

  @enforce_keys [:filter]
  defstruct [:filter]

  @doc false
  @spec from_resolution({:ok, filter()} | {:error, term()}) :: {:ok, t()} | {:error, term()}
  def from_resolution({:ok, filter}), do: {:ok, %__MODULE__{filter: filter}}
  def from_resolution(other), do: other

  @doc false
  @spec filter(t()) :: filter()
  def filter(%__MODULE__{filter: filter}), do: filter

  @typedoc false
  @type literal ::
          integer()
          | Decimal.t()
          | String.t()
          | boolean()
          | nil
          | {:array, [literal()]}
          | Object.t()
          | {:number, :positive_infinity | :negative_infinity | :nan}

  @typedoc false
  @type arithmetic_operator ::
          :add
          | :subtract
          | :multiply
          | :divide
          | :remainder

  @typedoc false
  @type operator ::
          arithmetic_operator()
          | :eq
          | :neq
          | :lt
          | :lte
          | :gt
          | :gte

  @typedoc false
  @type assignment_operator ::
          :assign | :update | {:compound, arithmetic_operator() | :alternative}
  @typedoc false
  @type pattern_binding :: {[filter()], [reference()]}

  @typedoc false
  @type filter ::
          :identity
          | :empty
          | :env
          | :explode
          | :flatten
          | :fromjson
          | :halt
          | :implode
          | :input
          | :input_filename
          | :input_line_number
          | :inputs
          | :iterate
          | :join_value
          | :keys
          | :keys_unsorted
          | :length
          | :new_label
          | :now
          | :not
          | :tojson
          | :toboolean
          | :tonumber
          | :tostring
          | :truthy
          | :type
          | :utf8bytelength
          | {:literal, literal()}
          | {:array, filter()}
          | {:reverse_array, filter()}
          | {:to_entries, filter()}
          | {:object, [{filter(), filter() | :shorthand}]}
          | {:negate, filter()}
          | {:binary, operator(), filter(), filter()}
          | {:conditional, filter(), filter(), filter()}
          | {:alternative, filter(), filter()}
          | {:assignment, assignment_operator(), filter(), filter()}
          | {:try, filter(), filter()}
          | {:raise, filter()}
          | {:format_value, String.t()}
          | {:format_filter, filter()}
          | {:number_predicate, :infinite | :nan | :normal}
          | {:numeric, atom(), [filter()]}
          | {:module_metadata, map()}
          | {:time, :gmtime | :localtime | :mktime}
          | {:time_format, :strptime | :strftime | :strflocaltime, filter()}
          | {:halt_error, filter()}
          | {:report, :debug | :stderr}
          | {:lookup, :bsearch | :strindices, filter()}
          | {:path, filter()}
          | {:getpath, filter()}
          | {:setpath, filter(), filter()}
          | {:delpaths, filter()}
          | {:has, filter()}
          | {:order, :sort | :unique | :min | :max}
          | {:order_by, :sort | :group | :unique | :min | :max, filter()}
          | {:quantify, boolean(), filter(), filter()}
          | {:flatten, filter()}
          | {:range, filter(), filter()}
          | {:range, filter(), filter(), filter()}
          | {:limit, filter(), filter()}
          | {:first, filter()}
          | {:last, filter()}
          | {:nth, filter(), filter()}
          | {:indices, filter()}
          | {:contains, filter()}
          | {:string_predicate, :startswith | :endswith, filter()}
          | {:trim, :both | :left | :right}
          | {:split, filter()}
          | {:regex_match, filter(), filter(), filter()}
          | {:prepared_regex, BeamJQ.RegexEngine.preparation(), boolean()}
          | {:recurse, filter()}
          | {:variable, reference()}
          | {:bind, reference(), filter(), filter()}
          | {:destructure, pattern_binding(), filter(), filter()}
          | {:fold, filter(), reference() | pattern_binding(), filter(), filter(),
             :reduce | {:foreach, filter()}}
          | {:define, reference(), [reference()], filter(), filter()}
          | {:call, reference(), [filter()]}
          | {:index, filter(), filter(), boolean()}
          | {:access, String.t() | integer()}
          | {:slice, integer() | nil, integer() | nil}
          | {:optional, filter()}
          | {:optional_access, filter()}
          | {:comma, [filter()]}
          | {:pipe, filter(), filter()}

  @typedoc "Pass the compiled program to `BeamJQ.stream/3` for each input source."
  @opaque t :: %__MODULE__{filter: filter()}
end
