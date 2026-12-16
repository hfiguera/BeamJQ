defmodule BeamJQ.TimeZone do
  @moduledoc false

  import BeamJQ.Internal, only: [defverified: 2]

  @utc {0, "UTC"}

  def period("UTC", _timestamp), do: @utc
  def period("", _timestamp), do: @utc

  def period(zone, timestamp) do
    case File.read(zone_path(zone)) do
      {:ok, data} -> period_from_data(data, timestamp)
      {:error, _reason} -> @utc
    end
  end

  defverified period_from_data(data, timestamp) do
    case time_block(data) do
      {:ok, block, width} -> read_period(block, width, timestamp)
      :error -> @utc
    end
  end

  defp zone_path(nil), do: "/etc/localtime"
  defp zone_path(<<":", path::binary>>), do: zone_path(path)
  defp zone_path(<<"/", _::binary>> = path), do: path
  defp zone_path(zone), do: Path.join("/usr/share/zoneinfo", zone)

  defverified time_block(<<"TZif", version, _::binary>> = data) when version in [?2, ?3, ?4] do
    with {:ok, {counts, rest}} <- header(data),
         skip = block_size(counts, 4),
         <<_::binary-size(^skip), next::binary>> <- rest,
         {:ok, block} <- header(next) do
      {:ok, block, 8}
    else
      _invalid -> :error
    end
  end

  defverified time_block(data) do
    with {:ok, block} <- header(data), do: {:ok, block, 4}
  end

  defp header(
         <<"TZif", _version, _::binary-size(15), ut::32, standard::32, leap::32, transitions::32,
           types::32, abbreviations::32, rest::binary>>
       ) do
    {:ok, {{ut, standard, leap, transitions, types, abbreviations}, rest}}
  end

  defp header(_data), do: :error

  defp block_size({ut, standard, leap, transitions, types, abbreviations}, width),
    do: transitions * (width + 1) + types * 6 + abbreviations + leap * (width + 4) + standard + ut

  defverified read_period({{_, _, _, count, types, abbreviations}, data}, width, timestamp) do
    time_bytes = count * width
    type_bytes = types * 6

    case data do
      <<times::binary-size(^time_bytes), indices::binary-size(^count),
        records::binary-size(^type_bytes), names::binary-size(^abbreviations), _::binary>> ->
        record = find_index(times, indices, width * 8, timestamp, 0)
        period_record(records, names, record * 6)

      _invalid ->
        @utc
    end
  end

  def find_index(<<>>, <<>>, _bits, _timestamp, index), do: index

  def find_index(times, <<index, indices::binary>>, bits, timestamp, previous) do
    <<time::signed-size(^bits), rest::binary>> = times
    if time > timestamp, do: previous, else: find_index(rest, indices, bits, timestamp, index)
  end

  defp period_record(records, names, position) do
    case records do
      <<_::binary-size(^position), offset::signed-32, _dst, name, _::binary>>
      when name < byte_size(names) ->
        abbreviation = names |> binary_part(name, byte_size(names) - name) |> :binary.split(<<0>>)
        {offset, hd(abbreviation)}

      _invalid ->
        @utc
    end
  end
end
