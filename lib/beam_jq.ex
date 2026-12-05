defmodule BeamJQ do
  @moduledoc """
  Compile jq filters and stream their results over Elixir values.

  Supports scalar literals, array and object constructors, field access,
  indexing, iteration, slicing, optional filters, arithmetic, comparisons,
  boolean operators, conditionals, alternatives, error handlers, variable
  bindings, user-defined filters, reduce, foreach, assignments, explicit path
  operations, recursive descent, recurse, select, map, map_values, length, type,
  keys, has, sorting, grouping, uniqueness filters, minima and maxima, add,
  any, all, flatten, range, limit, first, last, nth, index, rindex, indices,
  contains, inside, startswith, endswith, ltrimstr, rtrimstr, trimstr, trim,
  ltrim, rtrim, explode, implode, split, join, ascii_downcase, ascii_upcase,
  tonumber, tostring, tojson, fromjson, formatters, string interpolation,
  comma and pipe expressions, input streams, collection transforms, and
  generators from jq's standard library.
  """

  alias BeamJQ.{Compiler, Evaluator, Program, RuntimeError}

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

  Pass :module_paths to look up imports in additional directories, :source_name
  to identify the program source, or :bindings to supply named jq variables.
  Pass :arguments to populate $ARGS.positional.
  """
  @spec compile(String.t(), keyword()) :: {:ok, Program.t()} | {:error, String.t()}
  def compile(source, options \\ []) when is_binary(source) do
    Compiler.compile(source, compile_options!(options))
  end

  @doc """
  Returns a lazy stream of results for a compiled filter and an enumerable of
  JSON-compatible Elixir values. Wrap a single input value in a list.

  By default, each value becomes the current input in turn. The inputs builtin
  emits and consumes all remaining values from the same enumerable. The input
  builtin consumes one value and raises a catchable error at end of input.

  Pass the null_input option to evaluate once with nil as the current input.
  The supplied values are then available to input and inputs.

  Pass a time_zone name to use for local date and time filters.

  Pass unary functions as on_debug and on_stderr to receive values from the
  corresponding jq filters. Set input_filename to describe the input source.

  Evaluation errors raise BeamJQ.RuntimeError as the stream is consumed. With
  on_error: :emit, errors are emitted as {:error, exception} and evaluation
  continues with the next input value.
  """
  @spec stream(Program.t(), Enumerable.t(value()), keyword()) ::
          Enumerable.t(value() | {:error, RuntimeError.t()})
  def stream(program, values, options \\ []) do
    options = stream_options!(options, System.get_env("TZ"))
    null_input = options[:null_input]
    on_error = options[:on_error]

    case stream_mode(null_input, on_error) do
      {:ok, null_input, on_error} ->
        Evaluator.stream(program, values, null_input, on_error, options)

      :invalid_null_input ->
        raise ArgumentError, "expected :null_input to be a boolean, got: #{inspect(null_input)}"

      :invalid_on_error ->
        raise ArgumentError, "expected :on_error to be :raise or :emit, got: #{inspect(on_error)}"
    end
  end

  defp compile_options!(options) do
    validate_options!(options,
      module_paths: [],
      source_name: "<top-level>",
      bindings: %{},
      arguments: []
    )
  end

  defp stream_options!(options, time_zone) do
    validate_options!(options,
      null_input: false,
      on_error: :raise,
      time_zone: time_zone,
      input_filename: "<stdin>",
      on_debug: nil,
      on_stderr: nil
    )
  end

  defp validate_options!(options, defaults) do
    case Keyword.validate(options, defaults) do
      {:ok, validated} -> validated
      # Let Keyword format unknown and duplicate key diagnostics.
      {:error, _keys} -> Keyword.validate!(options, defaults)
    end
  end

  defp stream_mode(null_input, _on_error) when not is_boolean(null_input), do: :invalid_null_input

  defp stream_mode(null_input, on_error) when on_error in [:raise, :emit],
    do: {:ok, null_input, on_error}

  defp stream_mode(_null_input, _on_error), do: :invalid_on_error
end
