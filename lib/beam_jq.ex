defmodule BeamJQ do
  @moduledoc """
  Compile jq filters and stream their results over Elixir values.

  The first evaluator slice supports identity, empty output, null, the empty
  array, integer literals, comma expressions, and the inputs builtin.
  """

  alias BeamJQ.{Compiler, Evaluator, Program}

  @type value ::
          nil
          | boolean()
          | integer()
          | float()
          | String.t()
          | [value()]
          | %{optional(String.t()) => value()}

  @doc """
  Compiles a filter for reuse with any number of input streams.

  Returns an error message if the source is outside the supported grammar.
  """
  @spec compile(String.t()) :: {:ok, Program.t()} | {:error, String.t()}
  def compile(source) when is_binary(source), do: Compiler.compile(source)

  @doc """
  Returns a lazy stream of results for a compiled filter and an enumerable of
  JSON-compatible Elixir values. Wrap a single input value in a list.

  By default, each value becomes the current input in turn. The inputs builtin
  emits and consumes all remaining values from the same enumerable.

  Pass the null_input option to evaluate once with nil as the current input.
  The supplied values are then available to the inputs builtin.
  """
  @spec stream(Program.t(), Enumerable.t(value()), keyword()) :: Enumerable.t(value())
  def stream(%Program{} = program, values, options \\ []) do
    case Keyword.validate!(options, null_input: false) do
      [null_input: null_input] when is_boolean(null_input) ->
        Evaluator.stream(program, values, null_input)

      [null_input: value] ->
        raise ArgumentError, "expected :null_input to be a boolean, got: #{inspect(value)}"
    end
  end
end
