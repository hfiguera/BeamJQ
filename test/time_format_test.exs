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

  test "week 53 can cross into January and week zero cannot precede January 1" do
    {:ok, program} =
      BeamJQ.compile(~S'try (strptime("%Y %W %w") | mktime | todate) catch "invalid"')

    inputs = ["2024 53 0", "2024 00 1", "2025 00 3", "2025 54 1"]

    assert Enum.to_list(BeamJQ.stream(program, inputs)) ==
             ["2025-01-05T00:00:00Z", "invalid", "2025-01-01T00:00:00Z", "invalid"]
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
