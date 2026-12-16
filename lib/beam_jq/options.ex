defmodule BeamJQ.Options do
  @moduledoc false

  def compile_options!(options) do
    validate_options!(options,
      module_paths: [],
      source_name: "<top-level>",
      bindings: %{},
      arguments: [],
      env: :system,
      allow_imports: true
    )
  end

  def stream_options!(options, time_zone) do
    validate_options!(options,
      null_input: false,
      on_error: :raise,
      time_zone: time_zone,
      input_filename: "<stdin>",
      on_debug: nil,
      on_stderr: nil
    )
  end

  defp validate_options!([], defaults), do: defaults

  defp validate_options!(options, defaults) do
    case Keyword.validate(options, defaults) do
      {:ok, validated} -> validated
      # Let Keyword format unknown and duplicate key diagnostics.
      {:error, _keys} -> Keyword.validate!(options, defaults)
    end
  end

  def stream_mode(null_input, _on_error) when not is_boolean(null_input), do: :invalid_null_input

  def stream_mode(null_input, on_error) when on_error in [:raise, :emit],
    do: {:ok, null_input, on_error}

  def stream_mode(_null_input, _on_error), do: :invalid_on_error
end
