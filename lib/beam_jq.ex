defmodule BeamJQ do
  @moduledoc """
  Runs jq filters on JSON-compatible Elixir values.

  Compile a filter once with `compile/2` and reuse it with `stream/3`.
  Each input can produce zero, one, or many results in filter order.

      iex> {:ok, program} = BeamJQ.compile(".items[] | .name")
      iex> cart = %{"items" => [%{"name" => "Tea"}, %{"name" => "Coffee"}]}
      iex> Enum.to_list(BeamJQ.stream(program, [cart]))
      ["Tea", "Coffee"]

  Only compile trusted filters. Filters can read environment variables,
  load files through imports, and run indefinitely. Use `:bindings` to
  pass application data separately from the filter source.
  """

  alias BeamJQ.{Compiler, Evaluator, Program, RuntimeError}

  @typedoc """
  A JSON value represented in Elixir. Objects use string keys, arrays use
  lists, and JSON `null` becomes `nil`.
  """
  @type value ::
          nil
          | boolean()
          | integer()
          | float()
          | String.t()
          | [value()]
          | %{optional(String.t()) => value()}

  @doc """
  Compiles a jq filter into a reusable `BeamJQ.Program`.

  Returns `{:ok, program}` on success or `{:error, message}` if the filter
  cannot be compiled. BeamJQ resolves imports and captures `$ENV` at compile
  time. The `env` filter reads the environment during evaluation.

  ## Options

    * `:bindings` — a map of named variables with string keys. The variables
      are also available in `$ARGS.named`. Defaults to `%{}`.
    * `:arguments` — a list of values for `$ARGS.positional`. Defaults to `[]`.
    * `:module_paths` — additional directories to search for imports and
      includes. Defaults to `[]`. By default, jq searches the current working
      directory first. Import metadata can override the search path.
    * `:source_name` — the filename reported by `$__loc__`. Defaults to
      `"<top-level>"`.

  ## Example

      iex> {:ok, program} = BeamJQ.compile(".[$key]", bindings: %{"key" => "id"})
      iex> Enum.to_list(BeamJQ.stream(program, [%{"id" => 42}]))
      [42]
  """
  @spec compile(String.t(), keyword()) :: {:ok, Program.t()} | {:error, String.t()}
  def compile(source, options \\ []) when is_binary(source) do
    Compiler.compile(source, compile_options!(options))
  end

  @doc """
  Returns a lazy stream of results for a compiled program.

  Each element of `values` is a separate input. Wrap a single document in
  a list, including when the document is itself an array. The jq filter
  `input` consumes the next value and raises a catchable error at the end
  of the source. `inputs` emits all remaining values.

  ## Options

    * `:null_input` — set to `true` to run once with `nil` and reserve all
      values for `input` and `inputs`. Defaults to `false`.
    * `:on_error` — defaults to `:raise`, which raises `BeamJQ.RuntimeError`
      during enumeration. Use `:emit` to receive `{:error, exception}` and
      continue with the next input. `halt_error` still ends the stream.
      Exceptions from the input enumerable propagate in either mode.
    * `:input_filename` — the name returned by `input_filename` after a read.
      Defaults to `"<stdin>"`.
    * `:time_zone` — the zone for local time filters, such as `"Asia/Tokyo"`.
      Defaults to the `TZ` environment variable or the system's local zone.
    * `:on_debug` and `:on_stderr` — optional one-argument functions that
      receive values sent to `debug` and `stderr`, respectively.

  ## Examples

      iex> {:ok, program} = BeamJQ.compile(".[]")
      iex> Enum.to_list(BeamJQ.stream(program, [[1, 2, 3]]))
      [1, 2, 3]

      iex> {:ok, program} = BeamJQ.compile("inputs")
      iex> Enum.take(BeamJQ.stream(program, 1..1_000_000, null_input: true), 3)
      [1, 2, 3]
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
