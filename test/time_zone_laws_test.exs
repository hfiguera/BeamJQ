defmodule BeamJQ.TimeZoneLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.TimeZone

  laws "fixed UTC zone" do
    cutoff(&File.read/1)
    cutoff(&TimeZone.zone_path/1)
    cutoff(&TimeZone.period_from_data/2)

    law(utc_zone_has_no_offset_at_any_timestamp(timestamp),
      ensures:
        {TimeZone.period("UTC", timestamp), TimeZone.period("", timestamp)} ===
          {{0, "UTC"}, {0, "UTC"}},
      proof: ~LEAN"""
      simp [«utc_zone_has_no_offset_at_any_timestamp:ensures/1», Elixir.BeamJQ.TimeZone.«period/2»]
      """
    )
  end

  laws "TZif decoding and period selection" do
    postlude("time_zone_header_laws")
    termination_suffix(&TimeZone.find_index/5, ~LEAN"partial_fixpoint")

    law(offset_switches_at_the_transition(timestamp),
      requires: is_integer(timestamp),
      ensures:
        (
          expected = if timestamp < 1_710_054_000, do: 0, else: 1
          TimeZone.find_index(<<1_710_054_000::signed-32>>, <<1>>, 32, timestamp, 0) === expected
        ),
      proof: ~LEAN"exact transition_law timestamp requires"
    )

    law(incomplete_tzif_magic_has_no_header(size),
      requires: size in [0, 1, 2, 3, 4],
      ensures: TimeZone.time_block(binary_part("TZif", 0, size)) === :error,
      proof: ~LEAN"""
      have choices : size = .integer 0 ∨ size = .integer 1 ∨ size = .integer 2 ∨ size = .integer 3 ∨ size = .integer 4 := by
        simp [«incomplete_tzif_magic_has_no_header:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl | rfl | rfl | rfl <;> (exact ⟨0, fun depth _ => by cbv⟩)
      """
    )

    law(tzif_block_with_a_missing_record_falls_back_to_utc(timestamp),
      ensures: TimeZone.read_period({{0, 0, 0, 0, 1, 0}, ""}, 4, timestamp) === {0, "UTC"},
      proof: ~LEAN"exact short_data_block_law timestamp"
    )

    law(empty_tzif_data_returns_utc(timestamp),
      ensures: TimeZone.period_from_data("", timestamp) === {0, "UTC"},
      proof: ~LEAN"exact empty_tzif_period_law timestamp"
    )
  end
end
