defmodule BeamJQ.Compiler do
  @moduledoc false

  alias BeamJQ.Program

  def compile(source) do
    with {:ok, filters} <- parse_filter(skip_whitespace(source), []) do
      {:ok, program(filters)}
    end
  end

  defp parse_filter(source, filters) do
    with {:ok, filter, rest} <- read_filter(source) do
      parse_separator(skip_whitespace(rest), [filter | filters])
    end
  end

  defp parse_separator("", filters), do: {:ok, Enum.reverse(filters)}

  defp parse_separator(<<",", rest::binary>>, filters) do
    parse_filter(skip_whitespace(rest), filters)
  end

  defp parse_separator(source, _filters),
    do: syntax_error("expected ',' or end of filter", source)

  defp read_filter(<<".", rest::binary>>), do: {:ok, :identity, rest}
  defp read_filter(<<"empty", rest::binary>>), do: {:ok, :empty, rest}
  defp read_filter(<<"inputs", rest::binary>>), do: {:ok, :inputs, rest}
  defp read_filter(<<"null", rest::binary>>), do: {:ok, {:literal, nil}, rest}

  defp read_filter(<<"[", rest::binary>>) do
    case skip_whitespace(rest) do
      <<"]", rest::binary>> -> {:ok, {:literal, []}, rest}
      _ -> {:error, "only the empty array literal [] is supported"}
    end
  end

  defp read_filter(<<first, _::binary>> = source) when first in ?0..?9 or first == ?- do
    case Integer.parse(source) do
      {number, rest} -> {:ok, {:literal, number}, rest}
      :error -> syntax_error("expected an integer literal", source)
    end
  end

  defp read_filter(source), do: syntax_error("expected a supported filter", source)

  defp skip_whitespace(<<char, rest::binary>>) when char in [?\s, ?\t, ?\r, ?\n],
    do: skip_whitespace(rest)

  defp skip_whitespace(source), do: source

  defp syntax_error(message, ""), do: {:error, "#{message} at end of source"}

  defp syntax_error(message, source),
    do: {:error, "#{message} near #{inspect(source, printable_limit: 24)}"}

  defp program(filters) do
    case Enum.split_while(filters, &(&1 != :inputs)) do
      {prefix, []} ->
        %Program{filters: prefix}

      {prefix, [:inputs | suffix]} ->
        # In a comma expression, the first inputs consumes the entire source.
        %Program{filters: prefix, after_inputs: Enum.reject(suffix, &(&1 == :inputs))}
    end
  end
end
