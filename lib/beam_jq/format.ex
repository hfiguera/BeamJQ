defmodule BeamJQ.Format do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  import BeamJQ.Number, only: [is_numeric: 1]
  alias BeamJQ.{JSON, RuntimeError}

  @html %{?& => "&amp;", ?< => "&lt;", ?> => "&gt;", ?' => "&apos;", ?" => "&quot;"}
  @tsv %{?\t => "\\t", ?\r => "\\r", ?\n => "\\n", ?\\ => "\\\\"}
  @csv %{?" => "\"\""}
  @shell %{?' => "'\\''"}
  @base64_alphabet 0..255
                   |> Enum.map(&(&1 in ?A..?Z or &1 in ?a..?z or &1 in ?0..?9 or &1 in [?+, ?/]))
                   |> List.to_tuple()

  @compile {:inline, base64_digit?: 1}

  def run("json", value), do: {:ok, JSON.encode(value)}
  def run("html", value), do: {:ok, escape(as_text(value), @html)}
  def run("uri", value), do: {:ok, URI.encode(as_text(value), &URI.char_unreserved?/1)}
  def run("urid", value), do: decode_uri(as_text(value))
  def run("base64", value), do: {:ok, value |> as_text() |> Base.encode64()}
  def run("base64d", value), do: decode_base64(as_text(value))

  def run(name, {:array, items}) when name in ["csv", "tsv", "sh"], do: row(items, name)
  def run(name, items) when name in ["csv", "tsv", "sh"] and is_list(items), do: row(items, name)
  def run("sh", value), do: row([value], "sh")

  def run(name, value) when name in ["csv", "tsv"],
    do: type_error(value, "cannot be #{name}-formatted, only array")

  def run(name, _value) when is_binary(name),
    do: {:error, RuntimeError.from_value(name <> " is not a valid format")}

  def run(name, _value), do: type_error(name, "is not a valid format")

  defverified as_text(value) when is_binary(value), do: value
  defverified as_text(value), do: JSON.encode(value)

  defp escape(string, replacements), do: escape(string, replacements, "")

  defp escape("", _replacements, output), do: output

  defp escape(<<byte, rest::binary>>, replacements, output) do
    escaped = escape_byte(byte, replacements)
    escape(rest, replacements, output <> escaped)
  end

  defp escape_byte(0, _replacements), do: "\\0"

  defp escape_byte(byte, replacements) do
    case replacements do
      %{^byte => escaped} -> escaped
      _ -> <<byte>>
    end
  end

  defverified decode_uri(text) do
    with true <- valid_uri_escapes?(text),
         decoded = URI.decode(text),
         true <- String.valid?(decoded) do
      {:ok, decoded}
    else
      _invalid -> type_error(text, "is not a valid uri encoding")
    end
  end

  defp hexadecimal?(byte), do: byte in ?0..?9 or byte in ?A..?F or byte in ?a..?f

  defverified valid_uri_escapes?(source) do
    case :binary.match(source, "%") do
      :nomatch ->
        true

      {position, 1} ->
        case source do
          <<_::binary-size(^position), ?%, high, low, rest::binary>> ->
            hexadecimal?(high) and hexadecimal?(low) and valid_uri_escapes?(rest)

          _malformed ->
            false
        end
    end
  end

  defp decode_base64(text) do
    case base64_input(text) do
      {:ok, digits} -> {:ok, digits |> Base.decode64!(padding: false) |> String.replace_invalid()}
      {:error, message} -> type_error(text, message)
    end
  end

  defverified base64_input(text) do
    [digits | _padding] = :binary.split(text, "=")

    cond do
      not valid_base64_digits?(digits) ->
        {:error, "is not valid base64 data"}

      rem(byte_size(digits), 4) == 1 ->
        {:error, "trailing base64 byte found"}

      true ->
        {:ok, digits}
    end
  end

  defp valid_base64_digits?(<<a, b, c, d, e, f, g, h, rest::binary>>) do
    base64_digit?(a) and base64_digit?(b) and base64_digit?(c) and base64_digit?(d) and
      base64_digit?(e) and base64_digit?(f) and base64_digit?(g) and base64_digit?(h) and
      valid_base64_digits?(rest)
  end

  defp valid_base64_digits?(<<byte, rest::binary>>) do
    base64_digit?(byte) and valid_base64_digits?(rest)
  end

  defp valid_base64_digits?(""), do: true

  defp base64_digit?(byte), do: elem(@base64_alphabet, byte)

  defp row(items, format), do: row(items, format, [])

  defp row([], format, fields) do
    fields = :lists.join(separator(format), :lists.reverse(fields, []))
    {:ok, IO.iodata_to_binary(fields)}
  end

  defp row([value | rest], format, fields) do
    case field(value, format) do
      {:ok, field} -> row(rest, format, [field | fields])
      {:error, _reason} = error -> error
    end
  end

  defp field(value, format) when is_binary(value), do: {:ok, quote_field(value, format)}
  defp field(value, format) when value in [nil, {:number, :nan}] and format != "sh", do: {:ok, ""}

  defp field(value, _format) when is_nil(value) or is_boolean(value) or is_numeric(value),
    do: {:ok, JSON.encode(value)}

  defp field(value, "sh"), do: type_error(value, "can not be escaped for shell")
  defp field(value, _format), do: type_error(value, "is not valid in a csv row")

  defverified quote_field(value, "csv"), do: quote(value, ?", @csv)
  defverified quote_field(value, "tsv"), do: escape(value, @tsv)
  defverified quote_field(value, "sh"), do: quote(value, ?', @shell)

  defp quote(value, delimiter, replacements),
    do: <<delimiter, escape(value, replacements)::binary, delimiter>>

  defp separator("csv"), do: ","
  defp separator("tsv"), do: "\t"
  defp separator("sh"), do: " "

  defp type_error(value, message), do: {:error, RuntimeError.invalid_type(value, message)}
end
