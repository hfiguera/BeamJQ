defmodule BeamJQ.RegexEngineLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias BeamJQ.RegexEngine

  @compile {:no_warn_undefined,
            [{RegexEngine, :next_offset, 4}, {RegexEngine, :translate_escape, 1}]}

  laws "regex offset progression and word escapes", options: [maxRecDepth: 8192] do
    postlude("regex_engine_laws")

    law(global_matches_advance_at_least_one_byte(subject, start, length),
      requires: is_integer(start) and is_integer(length) and length >= 0,
      expects: RegexEngine.next_offset(subject, true, start, length) === start + max(length, 1),
      proof: ~LEAN"exact global_offset_law subject start length requires"
    )

    law(single_matches_advance_past_the_subject(subject, start, length),
      requires: is_binary(subject),
      expects: RegexEngine.next_offset(subject, false, start, length) === byte_size(subject) + 1,
      proof: ~LEAN"exact single_offset_law subject start length requires"
    )

    law(word_properties_translate_both_polarities(),
      expects:
        {RegexEngine.translate_escape("\\p{Word}"), RegexEngine.translate_escape("\\P{Word}"),
         RegexEngine.translate_escape("\\w")} === {"\\p{Xwd}", "\\P{Xwd}", "\\w"},
      proof: ~LEAN"cbv"
    )
  end
end
