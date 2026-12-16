defmodule BeamJQ.Time do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  import BeamJQ.Number, only: [is_numeric: 1]
  alias BeamJQ.{Number, RuntimeError, TimeFormat, TimeZone}

  @timestamp_error "error converting number of seconds since epoch to datetime"
  @epoch Calendar.ISO.date_to_iso_days(1970, 1, 1)
  @utc {0, "UTC"}

  def now, do: {:number, System.os_time(:microsecond) / 1_000_000}

  def run(:mktime, value, _zone) do
    with {:ok, timestamp} <- timestamp(value, "mktime"),
         :ok <- valid_mktime(timestamp) do
      {:ok, {:number, timestamp}}
    end
  end

  def run(mode, value, zone) when mode in [:gmtime, :localtime] do
    with {:ok, seconds} <- seconds(value, mode),
         {:ok, datetime} <- datetime(seconds, mode, zone) do
      {:ok, fields(datetime, seconds - floor(seconds))}
    end
  end

  def format(:strptime, value, pattern, zone) when is_binary(value) and is_binary(pattern) do
    case TimeFormat.parse(value, pattern, zone) do
      {:ok, parsed} ->
        {:ok, {:array, parsed}}

      :error ->
        error(~s|date "#{before_null(value)}" does not match format "#{before_null(pattern)}"|)
    end
  end

  def format(:strptime, _value, _pattern, _zone),
    do: error("strptime/1 requires string inputs and arguments")

  def format(mode, value, pattern, zone) when mode in [:strftime, :strflocaltime] do
    with :ok <- format_input(value, mode),
         :ok <- format_pattern(pattern, mode),
         {:ok, datetime} <- format_datetime(value, mode, zone) do
      result = TimeFormat.format(datetime, before_null(pattern))
      {:ok, result}
    end
  end

  defp format_input(value, _mode) when is_numeric(value) or is_list(value), do: :ok
  defp format_input({:array, _}, _mode), do: :ok
  defp format_input(_value, mode), do: error("#{mode}/1 requires parsed datetime inputs")
  defp format_pattern(pattern, _mode) when is_binary(pattern), do: :ok
  defp format_pattern(_pattern, mode), do: error("#{mode}/1 requires a string format")

  defp format_datetime(value, mode, zone) when is_numeric(value) do
    with {:ok, seconds} <- seconds(value, clock(mode)), do: datetime(seconds, clock(mode), zone)
  end

  defp format_datetime(value, mode, zone) do
    with {:ok, timestamp} <- timestamp(value, "#{mode}/1") do
      {offset, _name} =
        if mode == :strflocaltime, do: TimeZone.period(zone, timestamp), else: @utc

      datetime(timestamp - offset, clock(mode), zone)
    end
  end

  defp clock(:strftime), do: :gmtime
  defp clock(:strflocaltime), do: :localtime

  defp seconds(value, _mode) when is_numeric(value) do
    case Number.double(value) do
      seconds when is_float(seconds) -> {:ok, seconds}
      _invalid -> error(@timestamp_error)
    end
  end

  defp seconds(_value, mode), do: error("#{mode}() requires numeric inputs")

  defp datetime(seconds, mode, zone) do
    epoch = trunc(seconds)
    {offset, name} = if mode == :localtime, do: TimeZone.period(zone, epoch), else: @utc

    case DateTime.from_unix(epoch + offset) do
      {:ok, datetime} -> {:ok, %{datetime | zone_abbr: name, utc_offset: offset}}
      {:error, _reason} -> error(@timestamp_error)
    end
  end

  def fields(datetime, fraction \\ 0) do
    date = DateTime.to_date(datetime)

    {:array,
     [
       datetime.year,
       datetime.month - 1,
       datetime.day,
       datetime.hour,
       datetime.minute,
       datetime.second + fraction,
       rem(Date.day_of_week(date), 7),
       Date.day_of_year(date) - 1
     ]}
  end

  defp timestamp({:array, fields}, mode), do: timestamp(fields, mode)

  defp timestamp(fields, mode) when is_list(fields) do
    fields = Enum.take(fields, 8)

    if Enum.all?(fields, &valid_field?/1),
      do: {:ok, timestamp_of(fields)},
      else: error("#{mode} requires parsed datetime inputs")
  end

  defp timestamp(_value, mode), do: error("#{mode} requires array inputs")

  defp valid_field?(value) when is_numeric(value), do: Number.double(value) != :nan
  defp valid_field?(_value), do: false

  defp timestamp_of(fields) do
    defaults = [1900, 0, 0, 0, 0, 0]
    fields = Enum.map(fields, &integer_field(Number.double(&1)))
    [year, month, day, hour, minute, second | _] = fields ++ Enum.drop(defaults, length(fields))
    year = year + Integer.floor_div(month, 12)
    month = Integer.mod(month, 12) + 1
    days = Calendar.ISO.date_to_iso_days(year, month, 1) + day - 1 - @epoch
    days * 86_400 + hour * 3600 + minute * 60 + second
  end

  defverified integer_field(:negative_infinity), do: -2_147_483_648
  defverified integer_field(:positive_infinity), do: 2_147_483_647

  defverified integer_field(value),
    do: value |> trunc() |> min(2_147_483_647) |> max(-2_147_483_648)

  defp valid_mktime(-1), do: error("invalid gmtime representation")
  defp valid_mktime(-2), do: error("mktime not supported on this platform")
  defp valid_mktime(_timestamp), do: :ok

  defp before_null(string), do: string |> :binary.split(<<0>>) |> hd()
  defp error(message), do: {:error, RuntimeError.from_value(message)}
end
