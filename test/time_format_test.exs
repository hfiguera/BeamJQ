defmodule BeamJQ.TimeFormatTest do
  use ExUnit.Case, async: true

  test "both week conventions round trip every day across common and leap years" do
    days = Date.range(~D[2023-01-01], ~D[2025-12-31])
    timestamps = Enum.map(days, &(Date.diff(&1, ~D[1970-01-01]) * 86_400))

    for format <- ["%Y %W %w", "%Y %U %w"] do
      {:ok, program} =
        BeamJQ.compile("strftime($fmt) | strptime($fmt) | mktime", bindings: %{"fmt" => format})

      assert Enum.to_list(BeamJQ.stream(program, timestamps, time_zone: "UTC")) == timestamps
    end
  end

  test "week 53 can cross into January and invalid week zero follows the host parser" do
    {:ok, program} =
      BeamJQ.compile(~S'try (strptime("%Y %W %w") | mktime | todate) catch "invalid"')

    inputs = ["2024 53 0", "2024 00 1", "2025 00 3", "2025 54 1"]

    before_year = if :os.type() == {:unix, :linux}, do: "2022-11-24T00:00:00Z", else: "invalid"

    assert Enum.to_list(BeamJQ.stream(program, inputs)) ==
             ["2025-01-05T00:00:00Z", before_year, "2025-01-01T00:00:00Z", "invalid"]
  end

  test "Sunday weeks preserve the clock and trailing input on both sides of the year" do
    {:ok, program} = BeamJQ.compile(~S'try strptime("%Y %U %w %T") catch "invalid"')
    inputs = ["2024 00 0 12:34:56 tail", "2024 52 3 12:34:56 tail"]

    expected =
      case :os.type() do
        {:unix, :linux} ->
          [
            [2024, -1, -365, 12, 34, 56, 0, -1, " tail"],
            [2024, 11, 32, 12, 34, 56, 3, 366, " tail"]
          ]

        _ ->
          ["invalid", [2025, 0, 1, 12, 34, 56, 3, 0, " tail"]]
      end

    assert Enum.to_list(BeamJQ.stream(program, inputs)) == expected
  end

  test "incomplete week dates follow the host defaults" do
    {:ok, program} =
      BeamJQ.compile(
        ~S'[("2024 02" | strptime("%Y %W")), ("02 1" | strptime("%W %w"))] | map(.[0:3])'
      )

    expected =
      case :os.type() do
        {:unix, :darwin} -> [[2024, 0, 8], [1900, 0, 0]]
        _ -> [[2024, 0, 0], [1900, 0, 8]]
      end

    assert Enum.to_list(BeamJQ.stream(program, [nil])) == [expected]
  end

  test "explicit calendar dates and ordinal days take precedence over week dates" do
    {:ok, program} =
      BeamJQ.compile(
        ~S'[("2024-02-29 02 1" | strptime("%F %W %w")), ("2024 060 02 1" | strptime("%Y %j %W %w"))]'
      )

    leap_day = [2024, 1, 29, 0, 0, 0, 4, 59]
    assert Enum.to_list(BeamJQ.stream(program, [nil])) == [[leap_day, leap_day]]
  end
end
