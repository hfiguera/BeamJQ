defmodule BeamJQ.TimeFormat do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  alias BeamJQ.{Time, TimeZone}

  @months ~w(January February March April May June July August September October November December)
  @days ~w(Monday Tuesday Wednesday Thursday Friday Saturday Sunday)
  # Don't let an invalid week like 54 backtrack into week 5 and weekday 4.
  @week_pattern ~S'5[0-3]|[0-4]\d|\d(?!\d)'
  @directives ~r/%(?:[EO])?.|[ \t\r\n]+/s
  @formats %{
    "c" => "%a %b %e %T %Y",
    "D" => "%m/%d/%y",
    "F" => "%Y-%m-%d",
    "R" => "%H:%M",
    "r" => "%I:%M:%S %p",
    "T" => "%H:%M:%S",
    "x" => "%m/%d/%y",
    "X" => "%H:%M:%S"
  }
  @numeric %{
    "C" => {:century, ~S(\d{1,2})},
    "Y" => {:year, ~S(\d{1,4})},
    "y" => {:year_short, ~S(\d{1,2})},
    "m" => {:month, ~S(1[0-2]|0?[1-9])},
    "d" => {:day, ~S(3[01]|[12]\d|0?[1-9])},
    "e" => {:day, ~S( *3[01]| *[12]\d| *0?[1-9])},
    "H" => {:hour, ~S(2[0-3]|[01]?\d)},
    "k" => {:hour, ~S( *2[0-3]| *[01]?\d)},
    "I" => {:hour12, ~S(1[0-2]|0?[1-9])},
    "l" => {:hour12, ~S( *1[0-2]| *0?[1-9])},
    "M" => {:minute, ~S([0-5]?\d)},
    "S" => {:second, ~S(6[01]|[0-5]?\d)},
    "j" => {:year_day, ~S(36[0-6]|3[0-5]\d|[0-2]?\d\d?)},
    "w" => {:week_day, "[0-6]"},
    "u" => {:week_day_iso, "[1-7]"},
    "U" => {{:week, 0}, @week_pattern},
    "W" => {{:week, 1}, @week_pattern},
    "s" => {:epoch, ~S(-?\d+)}
  }
  @iso8601 "%Y-%m-%dT%H:%M:%SZ"
  @iso_pattern ~r/\A(\d{1,4})-(1[0-2]|0?[1-9])-(3[01]|[12]\d|0?[1-9])T(2[0-3]|[01]?\d):([0-5]?\d):(6[01]|[0-5]?\d)Z(.*)\z/s
  @iso_fields [:year, :month, :day, :hour, :minute, :second]
  @epoch Calendar.ISO.date_to_iso_days(1970, 1, 1)

  def format(datetime, pattern) do
    pattern
    |> tokenize()
    |> Enum.map_join(&format_token(&1, datetime))
  end

  defp format_token(<<"%", directive::binary>>, datetime),
    do: format_directive(directive, datetime)

  defp format_token(text, _datetime), do: text

  defp format_directive("%", _datetime), do: "%"
  defp format_directive("n", _datetime), do: "\n"
  defp format_directive("t", _datetime), do: "\t"
  defp format_directive("s", datetime), do: datetime |> DateTime.to_unix() |> Integer.to_string()
  defp format_directive("C", datetime), do: datetime.year |> div(100) |> pad(2, "0")
  defp format_directive("e", datetime), do: pad(datetime.day, 2, " ")
  defp format_directive("k", datetime), do: pad(datetime.hour, 2, " ")
  defp format_directive("l", datetime), do: pad(Integer.mod(datetime.hour - 1, 12) + 1, 2, " ")

  defp format_directive("u", datetime),
    do: datetime |> DateTime.to_date() |> Date.day_of_week() |> Integer.to_string()

  defp format_directive("w", datetime),
    do: datetime |> DateTime.to_date() |> Date.day_of_week() |> rem(7) |> Integer.to_string()

  defp format_directive("j", datetime),
    do: datetime |> DateTime.to_date() |> Date.day_of_year() |> pad(3, "0")

  defp format_directive("h", datetime), do: Calendar.strftime(datetime, "%b")

  defp format_directive("P", datetime),
    do: datetime |> Calendar.strftime("%p") |> String.downcase()

  defp format_directive(directive, datetime) when directive in ["U", "W"] do
    date = DateTime.to_date(datetime)
    weekday = Date.day_of_week(date)
    offset = if directive == "W", do: weekday - 1, else: rem(weekday, 7)
    pad(week_number(Date.day_of_year(date), offset), 2, "0")
  end

  defp format_directive(directive, datetime) when directive in ["G", "g", "V"] do
    {year, week} = :calendar.iso_week_number({datetime.year, datetime.month, datetime.day})

    case directive do
      "G" -> pad(year, 4, "0")
      "g" -> pad(Integer.mod(year, 100), 2, "0")
      "V" -> pad(week, 2, "0")
    end
  end

  defp format_directive(directive, datetime) when is_map_key(@formats, directive),
    do: format(datetime, Map.fetch!(@formats, directive))

  defp format_directive(directive, datetime) do
    Calendar.strftime(datetime, "%" <> directive)
  rescue
    ArgumentError -> if :os.type() == {:unix, :darwin}, do: directive, else: "%" <> directive
  end

  defp pad(number, width, fill),
    do: number |> Integer.to_string() |> String.pad_leading(width, fill)

  defverified week_number(ordinal, offset), do: div(ordinal + 6 - offset, 7)

  def parse(input, pattern, zone) do
    input = before_null(input)

    with {:ok, compiled, names} <- parser(before_null(pattern)),
         [_match | captures] <- Regex.run(compiled, input) do
      {rest, fields} = List.pop_at(captures, -1)
      parse_result(rest, Enum.zip(names, fields), zone)
    else
      _error -> :error
    end
  end

  defp parser(@iso8601), do: {:ok, @iso_pattern, @iso_fields}

  defp parser(pattern) do
    with {:ok, body, names} <- compile_tokens(tokenize(pattern), [], []),
         {:ok, compiled} <- Regex.compile("\\A" <> body <> "(.*)\\z", "s") do
      {:ok, compiled, names}
    end
  end

  defp compile_tokens([], chunks, names),
    do: {:ok, chunks |> Enum.reverse() |> IO.iodata_to_binary(), Enum.reverse(names)}

  defp compile_tokens([<<"%", directive::binary>> | tail], chunks, names)
       when is_map_key(@formats, directive),
       do: compile_tokens(tokenize(Map.fetch!(@formats, directive)) ++ tail, chunks, names)

  defp compile_tokens([token | tail], chunks, names) do
    case parse_token(token) do
      {:capture, name, pattern} ->
        compile_tokens(tail, [["(", pattern, ")"] | chunks], [name | names])

      {:text, pattern} ->
        compile_tokens(tail, [pattern | chunks], names)

      :error ->
        :error
    end
  end

  defp parse_token("%%"), do: {:text, "%"}
  defp parse_token(token) when token in ["%n", "%t"], do: {:text, "\\s*"}

  defp parse_token(<<"%", code::binary>>) when is_map_key(@numeric, code) do
    {name, pattern} = Map.fetch!(@numeric, code)
    {:capture, name, pattern}
  end

  defp parse_token(token) when token in ["%b", "%B", "%h"],
    do: {:capture, :month_name, words(@months)}

  defp parse_token(token) when token in ["%a", "%A"],
    do: {:capture, :day_name, words(@days)}

  defp parse_token("%p"), do: {:capture, :period, "(?i:AM|PM)"}
  defp parse_token("%z"), do: {:capture, :zone_offset, ~S'Z|[+-]\d{2}(?::?\d{2})?'}
  defp parse_token("%Z"), do: {:capture, :zone_name, "[A-Za-z][A-Za-z0-9_+/-]*"}
  defp parse_token(<<"%", _::binary>>), do: :error

  defp parse_token(text) do
    if String.trim(text) == "", do: {:text, "\\s*"}, else: {:text, Regex.escape(text)}
  end

  defp words(names) do
    abbreviated = Enum.map(names, &binary_part(&1, 0, 3))
    "(?i:" <> Enum.join(names ++ abbreviated, "|") <> ")"
  end

  defp parse_result(<<char, _::binary>>, _captures, _zone)
       when char not in [?\s, ?\t, ?\r, ?\n, ?\v, ?\f],
       do: :error

  defp parse_result(rest, captures, zone) do
    fields = Map.new(captures, &parsed_field/1)

    with {:ok, parts} <- complete_fields(fields, zone) do
      {:ok, if(rest == "", do: parts, else: parts ++ [rest])}
    end
  end

  defp parsed_field({field, text}) when field in [:period, :zone_offset, :zone_name],
    do: {field, String.upcase(text)}

  defp parsed_field({:month_name, text}), do: {:month_name, word_index(text, @months) + 1}
  defp parsed_field({:day_name, text}), do: {:week_day, rem(word_index(text, @days) + 1, 7)}
  defp parsed_field({:week_day_iso, text}), do: {:week_day, rem(String.to_integer(text), 7)}
  defp parsed_field({{:week, start}, text}), do: {:week, {start, String.to_integer(text)}}
  defp parsed_field({field, text}), do: {field, text |> String.trim() |> String.to_integer()}

  defp word_index(text, names) do
    normalized = String.downcase(text)
    Enum.find_index(names, &String.starts_with?(String.downcase(&1), normalized))
  end

  defp complete_fields(%{epoch: epoch}, _zone) do
    case DateTime.from_unix(epoch) do
      {:ok, datetime} ->
        {:array, values} = Time.fields(datetime)
        {:ok, values}

      {:error, _reason} ->
        :error
    end
  end

  defp complete_fields(values, zone) do
    with {year, month, day, iso_day} <- calendar_date(values, year(values)) do
      hour = hour(values)
      minute = Map.get(values, :minute, 0)
      second = Map.get(values, :second, 0)
      yday = iso_day - Calendar.ISO.date_to_iso_days(year, 1, 1)
      wday = parsed_weekday(iso_day, year, month)
      parts = [year, month - 1, day, hour, minute, second, wday, yday]
      with_zone(parts, values, iso_day, zone)
    end
  end

  # On macOS jq recomputes the weekday in set_tm_wday. Its January/February
  # adjustment leaves the century unchanged in non-leap century years.
  defp parsed_weekday(iso_day, year, month)
       when month in [1, 2] and rem(year, 100) == 0 and rem(year, 400) != 0 do
    adjustment = if :os.type() == {:unix, :darwin}, do: -1, else: 0
    Integer.mod(iso_day - @epoch + 4 + adjustment, 7)
  end

  defp parsed_weekday(iso_day, _year, _month), do: Integer.mod(iso_day - @epoch + 4, 7)

  defp calendar_date(%{year_day: yday} = values, year) when not is_map_key(values, :day) do
    date = Date.add(Date.new!(year, 1, 1), yday - 1)
    date_fields(year, date.month, date.day)
  end

  defp calendar_date(%{week: {start, week}} = values, year) when not is_map_key(values, :day) do
    if week_fields_present?(values) do
      week_date(year, start, week, Map.get(values, :week_day, start))
    else
      default_date(values, year)
    end
  end

  defp calendar_date(values, year), do: default_date(values, year)

  defp default_date(values, year) do
    month = Map.get(values, :month, Map.get(values, :month_name, 1))
    date_fields(year, month, Map.get(values, :day, 0))
  end

  defp date_fields(year, month, day),
    do: {year, month, day, Calendar.ISO.date_to_iso_days(year, month, 1) + day - 1}

  # Darwin defaults to the first weekday when a year is present. glibc
  # requires a weekday and can use the default year.
  defp week_fields_present?(values) do
    case :os.type() do
      {:unix, :darwin} ->
        is_map_key(values, :year) or is_map_key(values, :year_short) or
          is_map_key(values, :century)

      _ ->
        is_map_key(values, :week_day)
    end
  end

  defp week_date(year, start, week, weekday) do
    january = Date.new!(year, 1, 1)
    first = 1 + Integer.mod(start - Date.day_of_week(january), 7)
    offset = Integer.mod(weekday - start, 7)
    ordinal = week_ordinal(first, week, offset)

    week_fields(january, ordinal, :os.type())
  end

  defverified week_ordinal(first, week, offset), do: first + (week - 1) * 7 + offset

  # The pinned jq-1.8.2 Linux amd64 binary emits month -1 for a weekday
  # before January 1. These observed day offsets are specific to that build.
  # Keep the actual ordinal for weekday and day-of-year calculations.
  defp week_fields(january, ordinal, {:unix, :linux}) when ordinal < 1 do
    offset = if Date.leap_year?(january), do: 365, else: 255
    {january.year, 0, ordinal - offset, Date.to_gregorian_days(january) + ordinal - 1}
  end

  defp week_fields(_january, ordinal, _host) when ordinal < 1, do: :error

  defp week_fields(january, ordinal, host) do
    date = Date.add(january, ordinal - 1)

    # Linux keeps overflowing days in December until mktime normalizes them.
    if host == {:unix, :linux} and date.year != january.year do
      date_fields(january.year, 12, 31 + date.day)
    else
      {date.year, date.month, date.day, Date.to_gregorian_days(date)}
    end
  end

  defverified year(%{year: year}), do: year

  defverified year(%{century: century} = fields),
    do: century * 100 + Map.get(fields, :year_short, 0)

  defverified year(%{year_short: year}) when year < 69, do: 2000 + year
  defverified year(%{year_short: year}), do: 1900 + year
  defverified year(_fields), do: 1900

  defverified hour(%{hour12: hour, period: period}),
    do: rem(hour, 12) + if(period == "PM", do: 12, else: 0)

  defverified hour(fields), do: Map.get(fields, :hour, Map.get(fields, :hour12, 0))

  defp with_zone([_, _, _, hour, minute, second, _, _] = parts, fields, iso_day, zone) do
    offset = offset(fields)

    if not is_nil(offset) and :os.type() == {:unix, :darwin} do
      epoch = (iso_day - @epoch) * 86_400 + hour * 3600 + minute * 60 + second - offset
      {local_offset, _name} = TimeZone.period(zone, epoch)
      complete_fields(%{epoch: epoch + local_offset}, zone)
    else
      {:ok, parts}
    end
  end

  defp offset(%{zone_offset: <<sign, hours::binary-size(2), minutes::binary>>}) do
    minutes = String.trim_leading(minutes, ":")
    minutes = if minutes == "", do: 0, else: String.to_integer(minutes)
    multiplier = if sign == ?-, do: -1, else: 1
    multiplier * (3600 * String.to_integer(hours) + 60 * minutes)
  end

  defp offset(%{zone_offset: "Z"}), do: 0
  defp offset(%{zone_name: name}) when name in ["GMT", "UTC"], do: 0
  defp offset(_fields), do: nil

  defp before_null(string), do: string |> :binary.split(<<0>>) |> hd()

  defp tokenize(pattern) do
    @directives
    |> Regex.split(pattern, include_captures: true, trim: true)
    |> Enum.map(fn
      <<"%", modifier, code>> when modifier in [?E, ?O] -> <<"%", code>>
      token -> token
    end)
  end
end
