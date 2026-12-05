defmodule BeamJQ.TimeZoneLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.TimeZone

  @compile {:no_warn_undefined, {TimeZone, :time_block, 1}}
  @compile {:no_warn_undefined, {TimeZone, :read_period, 3}}
  @compile {:no_warn_undefined, {TimeZone, :period_from_data, 2}}

  laws "fixed UTC zone" do
    cutoff(&File.read/1)
    cutoff(&TimeZone.zone_path/1)
    cutoff(&TimeZone.period_from_data/2)

    law(utc_zone_has_no_offset_at_any_timestamp(timestamp),
      expects:
        {TimeZone.period("UTC", timestamp), TimeZone.period("", timestamp)} ===
          {{0, "UTC"}, {0, "UTC"}},
      proof: ~LEAN"""
      simp [«utc_zone_has_no_offset_at_any_timestamp:ensures/1», Elixir.BeamJQ.TimeZone.«period/2»]
      """
    )
  end

  laws "timezone transition index" do
    postlude("time_zone_laws")
    termination_suffix(&TimeZone.find_index/5, ~LEAN"partial_fixpoint")

    law(offset_switches_at_the_transition(timestamp),
      requires: is_integer(timestamp),
      expects:
        (
          expected = if timestamp < 1_710_054_000, do: 0, else: 1
          TimeZone.find_index(<<1_710_054_000::signed-32>>, <<1>>, 32, timestamp, 0) === expected
        ),
      proof: ~LEAN"exact transition_law timestamp requires"
    )
  end

  laws "TZif header and data block" do
    postlude("time_zone_header_laws")
    termination_suffix(&TimeZone.find_index/5, ~LEAN"partial_fixpoint")

    law(empty_tzif_data_has_no_header(),
      expects: TimeZone.time_block("") === :error,
      proof: ~LEAN"""
      refine ⟨0, ?_⟩
      intro depth bounded
      exact empty_header_law _
      """
    )

    law(tzif_block_with_a_missing_record_falls_back_to_utc(timestamp),
      expects: TimeZone.read_period({{0, 0, 0, 0, 1, 0}, ""}, 4, timestamp) === {0, "UTC"},
      proof: ~LEAN"exact short_data_block_law timestamp"
    )

    law(empty_tzif_data_returns_utc(timestamp),
      expects: TimeZone.period_from_data("", timestamp) === {0, "UTC"},
      proof: ~LEAN"exact empty_tzif_period_law timestamp"
    )
  end
end
