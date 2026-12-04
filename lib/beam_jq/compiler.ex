defmodule BeamJQ.Compiler do
  @moduledoc false

  alias BeamJQ.Program

  @identifier ~r/\A[A-Za-z_][A-Za-z_0-9]*/

  def compile(source) do
    with {:ok, filter, rest} <- parse_pipe(skip_whitespace(source)) do
      case rest do
        "" -> {:ok, %Program{filter: filter}}
        _ -> syntax_error("expected end of filter", rest)
      end
    end
  end

  defp parse_pipe(source) do
    case parse_comma(source, []) do
      {:ok, left, <<"|", rest::binary>>} ->
        with {:ok, right, rest} <- parse_pipe(skip_whitespace(rest)) do
          {:ok, {:pipe, left, right}, rest}
        end

      result ->
        result
    end
  end

  defp parse_comma(source, branches) do
    with {:ok, filter, rest} <- read_term(source),
         {:ok, filter, rest} <- read_accessors(filter, skip_whitespace(rest)) do
      case rest do
        <<",", rest::binary>> ->
          parse_comma(skip_whitespace(rest), [filter | branches])

        _ when branches == [] ->
          {:ok, filter, rest}

        _ ->
          {:ok, {:comma, Enum.reverse([filter | branches])}, rest}
      end
    end
  end

  defp read_term(<<".", rest::binary>>) do
    case read_dot(:identity, rest) do
      :none -> {:ok, :identity, rest}
      result -> result
    end
  end

  defp read_term(<<"empty", rest::binary>>), do: {:ok, :empty, rest}
  defp read_term(<<"inputs", rest::binary>>), do: {:ok, :inputs, rest}
  defp read_term(<<"null", rest::binary>>), do: {:ok, {:literal, nil}, rest}

  defp read_term(<<"(", rest::binary>>) do
    with {:ok, filter, rest} <- parse_pipe(skip_whitespace(rest)),
         {:ok, rest} <- close(rest, ")") do
      {:ok, filter, rest}
    end
  end

  defp read_term(<<"[", rest::binary>>) do
    case skip_whitespace(rest) do
      <<"]", rest::binary>> -> {:ok, {:literal, []}, rest}
      rest -> syntax_error("expected ']' for the empty array literal", rest)
    end
  end

  defp read_term(<<first, _::binary>> = source) when first in ?0..?9 or first == ?- do
    with {:ok, number, rest} <- read_integer(source), do: {:ok, {:literal, number}, rest}
  end

  defp read_term(source), do: syntax_error("expected a supported filter", source)

  defp read_accessors(filter, <<"[", rest::binary>>) do
    with {:ok, next, rest} <- read_bracket(filter, rest) do
      read_accessors(next, skip_whitespace(rest))
    end
  end

  defp read_accessors(filter, <<".", rest::binary>>) do
    case read_dot(filter, rest) do
      {:ok, next, rest} -> read_accessors(next, skip_whitespace(rest))
      :none -> syntax_error("expected a field or index after '.'", rest)
      {:error, _} = error -> error
    end
  end

  defp read_accessors(filter, rest), do: {:ok, filter, rest}

  defp read_dot(filter, source) do
    case Regex.run(@identifier, source, return: :index) do
      [{0, length}] ->
        <<key::binary-size(^length), rest::binary>> = source
        {:ok, access(filter, key), rest}

      nil ->
        read_dot_suffix(filter, skip_whitespace(source))
    end
  end

  defp read_dot_suffix(filter, <<"\"", _::binary>> = source) do
    with {:ok, key, rest} <- read_string(source), do: {:ok, access(filter, key), rest}
  end

  defp read_dot_suffix(filter, <<"[", rest::binary>>), do: read_bracket(filter, rest)
  defp read_dot_suffix(_filter, _rest), do: :none

  defp read_bracket(filter, source) do
    with {:ok, key, rest} <- read_index(skip_whitespace(source)),
         {:ok, rest} <- close(skip_whitespace(rest), "]") do
      {:ok, access(filter, key), rest}
    end
  end

  defp access(:identity, key), do: {:access, key}
  defp access(filter, key), do: {:pipe, filter, {:access, key}}

  defp read_index(<<"\"", _::binary>> = source), do: read_string(source)
  defp read_index(source), do: read_integer(source)

  defp read_string(source) do
    case JSON.decode(source, nil, []) do
      {key, nil, rest} when is_binary(key) -> {:ok, key, rest}
      {:error, _reason} -> syntax_error("expected a JSON string key", source)
    end
  end

  defp read_integer(<<"-", rest::binary>>) do
    with {:ok, value, rest} <- read_digits(skip_whitespace(rest)), do: {:ok, -value, rest}
  end

  defp read_integer(source), do: read_digits(source)

  defp read_digits(<<first, _::binary>> = source) when first in ?0..?9 do
    {number, rest} = Integer.parse(source)
    {:ok, number, rest}
  end

  defp read_digits(source), do: syntax_error("expected an integer", source)

  defp close(<<token::binary-size(1), rest::binary>>, token), do: {:ok, rest}
  defp close(source, token), do: syntax_error("expected '#{token}'", source)

  defp skip_whitespace(<<char, rest::binary>>) when char in [?\s, ?\t, ?\r, ?\n],
    do: skip_whitespace(rest)

  defp skip_whitespace(source), do: source

  defp syntax_error(message, ""), do: {:error, "#{message} at end of source"}

  defp syntax_error(message, source),
    do: {:error, "#{message} near #{inspect(source, printable_limit: 24)}"}
end
