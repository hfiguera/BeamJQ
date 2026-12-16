defmodule BeamJQ.RegexEngineLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.RegexEngine

  laws "UTF-8 byte offsets" do
    postlude("boundary_laws")
    termination_suffix(&RegexEngine.next_boundary/2, ~LEAN"partial_fixpoint")

    law(end_of_subject_is_a_boundary(string),
      requires: is_binary(string),
      ensures: RegexEngine.next_boundary(string, byte_size(string)) === byte_size(string),
      proof: ~LEAN"exact end_boundary string requires"
    )
  end

  laws "regex offset progression and word escapes", options: [maxRecDepth: 8192] do
    postlude("regex_engine_laws")

    law(global_matches_advance_at_least_one_byte(subject, start, length),
      requires: is_integer(start) and is_integer(length) and length >= 0,
      ensures: RegexEngine.next_offset(subject, true, start, length) === start + max(length, 1),
      proof: ~LEAN"exact global_offset_law subject start length requires"
    )

    law(single_matches_advance_past_the_subject(subject, start, length),
      requires: is_binary(subject),
      ensures: RegexEngine.next_offset(subject, false, start, length) === byte_size(subject) + 1,
      proof: ~LEAN"exact single_offset_law subject start length requires"
    )

    law(word_properties_translate_both_polarities(kind),
      requires: kind in [112, 80, 119, 87],
      ensures:
        (
          input =
            case kind do
              ?p -> "\\p{Word}"
              ?P -> "\\P{Word}"
              ?w -> "\\w"
              ?W -> "\\W"
            end

          RegexEngine.translate_escape(input) ===
            case kind do
              ?p -> "\\p{Xwd}"
              ?P -> "\\P{Xwd}"
              _ -> input
            end
        ),
      proof: ~LEAN"""
      have choices : kind = .integer 112 ∨ kind = .integer 80 ∨ kind = .integer 119 ∨ kind = .integer 87 := by
        simp [«word_properties_translate_both_polarities:requires/1», Lynx.Term.true] at requires
        grind
      rcases choices with rfl | rfl | rfl | rfl <;> cbv
      """
    )
  end
end
