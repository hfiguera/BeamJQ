defmodule BeamJQ.TimeFormatLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.TimeFormat

  @compile {:no_warn_undefined, [{TimeFormat, :year, 1}, {TimeFormat, :hour, 1}]}

  laws "calendar year and twelve-hour conversion" do
    postlude("time_format_laws")

    law(two_digit_years_use_the_century_cutoff(year),
      requires: is_integer(year),
      expects:
        TimeFormat.year(%{year_short: year}) === year + if(year <= 68, do: 2000, else: 1900),
      proof: ~LEAN"exact two_digit_year_law year requires"
    )

    law(hours_in_the_twelve_hour_clock_map_to_the_correct_half_day(hour),
      requires: is_integer(hour) and hour >= 1 and hour <= 12,
      expects:
        {TimeFormat.hour(%{hour12: hour, period: "AM"}),
         TimeFormat.hour(%{hour12: hour, period: "PM"})} ===
          {if(hour === 12, do: 0, else: hour), if(hour === 12, do: 12, else: hour + 12)},
      proof: ~LEAN"exact half_day_law hour requires"
    )
  end
end
